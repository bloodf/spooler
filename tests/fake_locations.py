"""Spoolman location reads and writes for the slot-link tests."""


def location_api(spools, writes):
    # Fixtures may add spools after creating the fake. Start the server on the first request.
    server = None

    def request(method, path, body=None):
        nonlocal server
        if server is None:
            server = {s["id"]: dict(s) for s in spools}
        if method == "GET" and path == "spool":
            return [dict(s) for s in server.values()]
        item = server[int(path.removeprefix("spool/"))]
        if method == "PATCH":
            writes.append((method, path, body))
            item.update(body)
        return dict(item)

    return request
