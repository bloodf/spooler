# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""The Python-worded texts in Turkish, by their English text. Data only, merged into i18n's table; its own file keeps
each module under Orca Cloud's 150 kB per file. Formal "siz"; terms: makara (spool), filament, profil (preset), yuva
(slot), araç kafası (toolhead), plaka, kayıt (booking), kurutma. Turkish typography uses U+2019 (’) as the apostrophe;
numbers use 1.234,5 and the sign of an amount comes before it."""

TEXT_TR: dict[str, str] = {
    "Spooler could not open its page.":
        "Spooler sayfasını açamadı.",
    "Set up Spooler":
        "Spooler’ı kurun",
    "Connect Spoolman":
        "Spoolman’a bağlanın",
    "Spooler reads your spools from Spoolman, a small inventory server on your network. Type the address you open it at.":
        "Spooler makaralarınızı ağınızdaki küçük bir stok sunucusu olan Spoolman’dan okur. Onu açtığınız adresi yazın.",
    "Spoolman address":
        "Spoolman adresi",
    "Spooler checks it in the next step.":
        "Spooler bunu sonraki adımda denetler.",
    "Check Spoolman":
        "Spoolman’ı denetle",
    "Spooler asks Spoolman for its version. Nothing is changed in Spoolman.":
        "Spooler Spoolman’dan sürümünü ister. Spoolman’da hiçbir şey değiştirilmez.",
    "Spoolman answers at {url}":
        "Spoolman {url} adresinde yanıt veriyor",
    "Spoolman version {version}":
        "Spoolman sürümü {version}",
    "Printers":
        "Yazıcılar",
    "U1 Control and Kobra Control run the Snapmaker U1 and the Anycubic Kobra from OrcaSlicer. With one of them, Spooler shows its printer's slots and spool links, and that plugin shows Spooler's stock.":
        "U1 Control ve Kobra Control, Snapmaker U1 ile Anycubic Kobra’yı OrcaSlicer’dan çalıştırır. Biri açıkken Spooler o yazıcının yuvalarını ve makara bağlantılarını gösterir, o eklenti de Spooler’ın stoğunu gösterir.",
    "Other printers":
        "Diğer yazıcılar",
    "Spooler also reads printers on your network from your printer presets' addresses: Klipper (Moonraker), Elegoo CANVAS, Anycubic in LAN mode, PrusaLink and OctoPrint. Check them, or add one, in Spooler's Printer tab.":
        "Spooler ayrıca ağınızdaki yazıcıları yazıcı profillerinizin adreslerinden okur: Klipper (Moonraker), Elegoo CANVAS, LAN modunda Anycubic, PrusaLink ve OctoPrint. Onları Spooler’ın Yazıcı sekmesinde kontrol edin ya da yeni bir tane ekleyin.",
    "All set":
        "Hazır",
    "Your spools show in the Spooler tab. Change any of this later in Settings, or run this guide again from Plugins > Run.":
        "Makaralarınız Spooler sekmesinde görünür. Bunların herhangi birini sonradan Ayarlar’dan değiştirebilir ya da bu kılavuzu Eklentiler > Çalıştır altından yeniden açabilirsiniz.",
    "Type Spoolman's address, like http://192.0.2.10:7912.":
        "Spoolman’ın adresini yazın, örneğin http://192.0.2.10:7912.",
    "Could not save the settings.":
        "Ayarlar kaydedilemedi.",
    "Opened Spooler's setup guide.":
        "Spooler’ın kurulum kılavuzu açıldı.",
    "Spooler's setup guide is already open.":
        "Spooler’ın kurulum kılavuzu zaten açık.",
    "Copy diagnostics":
        "Tanılamayı kopyala",
    "The log is at {path}.":
        "Günlük dosyası şurada: {path}.",
    "Spoolman refused to add the Use with field ({error}); nothing was written.":
        "Spoolman Birlikte kullan alanını eklemeyi reddetti ({error}); hiçbir şey yazılmadı.",
    "Signed in ({region})":
        "Oturum açıldı ({region})",
    "Signed in as {user} ({region})":
        "{user} olarak oturum açıldı ({region})",
    "Global":
        "Küresel",
    "China":
        "Çin",
    "slot {n} ({name})":
        "yuva {n} ({name})",
    "slots {n} ({name})":
        "yuvalar {n} ({name})",
    "needs {grams} of filament":
        "{grams} filament gerekiyor",
    "need {grams} of filament together":
        "birlikte {grams} filament gerekiyor",
    "the spool has {have}":
        "makarada {have} var",
    "the {count} spools have {have} between them":
        "{count} makarada toplam {have} var",
    " (only {matches} of {pool} matching spools are in {source})":
        " ({pool} eşleşen makaranın yalnızca {matches} tanesi {source} içinde)",
    "slot {n}":
        "yuva {n}",
    "slots {n}":
        "yuvalar {n}",
    "Slot {n}":
        "Yuva {n}",
    "Slots {n}":
        "Yuvalar {n}",
    "{name} ({slots}) has no drying date.":
        "{name} ({slots}) için kurutma tarihi yok.",
    "{name} ({slots}) was last dried {days} day ago.":
        "{name} ({slots}) en son {days} gün önce kurutuldu.",
    "{name} ({slots}) was last dried {days} days ago.":
        "{name} ({slots}) en son {days} gün önce kurutuldu.",
    "About {cost} of filament.":
        "Yaklaşık {cost} değerinde filament.",
    "Loaded {count} filament slot(s) from the printer. OrcaSlicer doesn't let plugins set slot colours, so a slot keeps its old colour until you pick its filament in the dropdown.":
        "Yazıcıdan {count} filament yuvası yüklendi. OrcaSlicer eklentilerin yuva renklerini ayarlamasına izin vermez, bu yüzden açılır listeden filamenti seçene kadar yuva eski rengini korur.",
    " No Spoolman filament matched slot(s) {slots}.":
        " {slots} yuvası için eşleşen Spoolman filamenti yok.",
    " Could not change slot(s) {slots}.":
        " {slots} yuvası değiştirilemedi.",
    "Spooler: {spool} is down to {grams} g":
        "Spooler: {spool} makarasında {grams} g kaldı",
    "Bambu blocked the request (HTTP 403)":
        "Bambu isteği engelledi (HTTP 403)",
    "Bambu Cloud returned an error (HTTP {code})":
        "Bambu Cloud bir hata döndürdü (HTTP {code})",
    "Bambu Cloud didn't sign you in":
        "Bambu Cloud oturumunuzu açmadı",
    "Bambu Cloud didn't accept your sign-in":
        "Bambu Cloud oturum açma bilgilerinizi kabul etmedi",
    "Bambu Cloud sent a reply Spooler doesn't understand":
        "Bambu Cloud, Spooler’ın anlamadığı bir yanıt gönderdi",
    "Signed in, but Spooler could not save the sign-in to {folder}":
        "Oturum açıldı, ancak Spooler oturum bilgilerini {folder} klasörüne kaydedemedi",
    "Enter your Bambu email and password":
        "Bambu e-posta adresinizi ve parolanızı girin",
    "Your sign-in timed out. Enter your email and password again":
        "Oturum açma süreniz doldu. E-posta adresinizi ve parolanızı yeniden girin",
    "Enter your Bambu Lab verification code":
        "Bambu Lab doğrulama kodunuzu girin",
    "Signed out":
        "Oturum kapatıldı",
    "Sign-in expired":
        "Oturum süresi doldu",
    "Your Bambu sign-in has expired":
        "Bambu oturumunuzun süresi doldu",
    "Another OrcaSlicer window is booking right now. Try again in a moment.":
        "Başka bir OrcaSlicer penceresi şu anda kayıt yapıyor. Birazdan yeniden deneyin.",
    "Spooler couldn't remove your saved Bambu sign-in.":
        "Spooler kayıtlı Bambu oturumunuzu silemedi.",
    "Your saved Bambu sign-in is unreadable":
        "Kayıtlı Bambu oturumunuz okunamıyor",
    "Open Settings and sign in to Bambu Cloud.":
        "Ayarlar’ı açın ve Bambu Cloud’da oturum açın.",
    "The spool source kept changing while loading; refresh to try again.":
        "Yükleme sırasında makara kaynağı sürekli değişti; yeniden denemek için yenileyin.",
    "{printer} now books its usage to spool {spool}.":
        "{printer} artık kullanımını {spool} makarasına kaydediyor.",
    "Spoolman refused it (HTTP {code})":
        "Spoolman bunu reddetti (HTTP {code})",
    "Spoolman isn't answering at {url}. Is it running?":
        "Spoolman {url} adresinde yanıt vermiyor. Çalışıyor mu?",
    "Spoolman at {url} took too long to answer.":
        "{url} adresindeki Spoolman’ın yanıtı fazla uzun sürdü.",
    "{url} wasn't found on your network.":
        "{url} ağınızda bulunamadı.",
    "Spooler couldn't reach Spoolman at {url}.":
        "Spooler {url} adresindeki Spoolman’a ulaşamadı.",
    "Spoolman at {url} answered with an error (HTTP {code}).":
        "{url} adresindeki Spoolman bir hatayla yanıt verdi (HTTP {code}).",
    "Could not reach {who} ({reason})":
        "{who} adresine ulaşılamadı ({reason})",
    "the connection was refused":
        "bağlantı reddedildi",
    "it took too long to answer":
        "yanıt vermesi fazla uzun sürdü",
    "its address wasn't found":
        "adresi bulunamadı",
    "no connection":
        "bağlantı yok",
    "Spooler couldn't read Spoolman's version, so it can't tell whether changing the dried date would erase this spool's other extra fields. Nothing was written; check the connection and try again.":
        "Spooler Spoolman’ın sürümünü okuyamadı, bu yüzden kurutma tarihini değiştirmenin bu makaranın diğer ek alanlarını silip silmeyeceğini söyleyemiyor. Hiçbir şey yazılmadı; bağlantıyı kontrol edip yeniden deneyin.",
    "Spooler couldn't read this spool's extra fields, and this Spoolman version replaces all of them on a change. Nothing was written.":
        "Spooler bu makaranın ek alanlarını okuyamadı ve Spoolman’ın bu sürümü bir değişiklikte hepsinin yerine geçiyor. Hiçbir şey yazılmadı.",
    "Could not open {url}.":
        "{url} açılamadı.",
    "Saved {path}":
        "{path} kaydedildi",
    "No web browser could be launched. Open this address yourself:\n{url}":
        "Hiçbir web tarayıcısı başlatılamadı. Bu adresi kendiniz açın:\n{url}",
    "Could not open the browser: {error}":
        "Tarayıcı açılamadı: {error}",
    ".":
        ".",
    ", ":
        ", ",
    " and ":
        " ve ",
    "Spooler: {text}":
        "Spooler: {text}",
    " (+{count} more, see the log)":
        " (+{count} tane daha, günlüğe bakın)",
    "The Spoolman address must start with http:// or https://.":
        "Spoolman adresi http:// ya da https:// ile başlamalıdır.",
    "No Spoolman URL configured yet":
        "Henüz bir Spoolman URL’si ayarlanmadı",
    "No Spoolman URL configured yet - click Settings to set one.":
        "Henüz bir Spoolman URL’si ayarlanmadı; ayarlamak için Ayarlar’a tıklayın.",
    "{url} answered, but not like Spoolman does":
        "{url} yanıt verdi, ama Spoolman gibi değil",
    "No OrcaSlicer user folder accepted the presets":
        "Hiçbir OrcaSlicer kullanıcı klasörü profilleri kabul etmedi",
    "The spool source changed in Settings while this ran, so Spooler stopped before writing anything more. Try again.":
        "Bu çalışırken makara kaynağı Ayarlar’da değişti, bu yüzden Spooler daha fazla bir şey yazmadan durdu. Yeniden deneyin.",
    "Spoolman is not the spool source.":
        "Makara kaynağı Spoolman değil.",
    "Open a Spooler preset in OrcaSlicer's filament settings and change it first.":
        "Önce OrcaSlicer’ın filament ayarlarında bir Spooler profili açıp değiştirin.",
    "Spoolman refused to add the OrcaSlicer preset field ({error}); nothing was written.":
        "Spoolman OrcaSlicer profil alanını eklemeyi reddetti ({error}); hiçbir şey yazılmadı.",
    "That preset is no longer one of this spool's. Refresh, then send it again.":
        "Bu profil artık bu makaranın profillerinden biri değil. Yenileyip yeniden gönderin.",
    "Select a printer in OrcaSlicer first, then send again.":
        "Önce OrcaSlicer’da bir yazıcı seçin, sonra yeniden gönderin.",
    "{name} can't be compared with a Spooler preset for this printer; nothing was sent.":
        "{name} bu yazıcı için bir Spooler profiliyle karşılaştırılamıyor; hiçbir şey gönderilmedi.",
    "{name} has no unsaved changes, and its saved settings match Spoolman: nothing to send.":
        "{name} profilinde kaydedilmemiş değişiklik yok ve kayıtlı ayarları Spoolman ile aynı: gönderilecek bir şey yok.",
    "{name} is linked to this spool only, and Spoolman keeps settings on the filament every spool of it shares; nothing was sent. Save your changes in the preset itself, or link the filament instead.":
        "{name} yalnızca bu makaraya bağlı ve Spoolman ayarları, tüm makaralarının paylaştığı filamente tutar; hiçbir şey gönderilmedi. Değişikliklerinizi profilin kendisine kaydedin ya da onun yerine filamenti bağlayın.",
    "{name} has no unsaved changes to send.":
        "{name} profilinde gönderilecek kaydedilmemiş değişiklik yok.",
    "{name} is no longer a Spooler preset. Refresh, then send it again.":
        "{name} artık bir Spooler profili değil. Yenileyip yeniden gönderin.",
    "The {field} field of {name}'s filament isn't a JSON object; fix it in Spoolman, then send again.":
        "{name} filaminin {field} alanı bir JSON nesnesi değil; Spoolman’da düzeltin, sonra yeniden gönderin.",
    "The {field} field of {name}'s filament changed in Spoolman and isn't a JSON object now; fix it in Spoolman, then send again.":
        "{name} filaminin {field} alanı Spoolman’da değişti ve artık bir JSON nesnesi değil; Spoolman’da düzeltin, sonra yeniden gönderin.",
    "Spooler: {name} has new calibrated values. Open Spooler to save them to Spoolman or skip them.":
        "Spooler: {name} için yeni kalibre edilmiş değerler var. Spoolman’a kaydetmek ya da atlamak için Spooler’ı açın.",
    "Sent {settings} to Spoolman for {name}.":
        "{name} için {settings} Spoolman’a gönderildi.",
    "Kept Spoolman's newer value for {settings}: the preset now has it, and your change stays unsaved; send again to use yours, or discard it.":
        "{settings} için Spoolman’ın daha yeni değeri korundu: profil artık onu taşıyor ve sizin değişikliğiniz kaydedilmeden kaldı; sizinkini kullanmak için yeniden gönderin ya da değişikliği atın.",
    "Not sent: {settings}. Spoolman's {field} field holds only calibration settings; colour, vendor, material and name come from its own fields.":
        "Gönderilmedi: {settings}. Spoolman’ın {field} alanı yalnızca kalibrasyon ayarlarını tutar; renk, üretici, malzeme ve ad onun kendi alanlarından gelir.",
    "The presets were not rebuilt: {error}":
        "Profiller yeniden oluşturulmadı: {error}",
    "The filament presets were not rebuilt: {error}":
        "Filament profilleri yeniden oluşturulmadı: {error}",
    "The filament presets could not be updated: {error}":
        "Filament profilleri güncellenemedi: {error}",
    "No preset was made on one or more printers for these filaments, as OrcaSlicer has no preset of their material there: {names}. Pick a base preset for their material in Settings > Presets > Advanced tuning.":
        "OrcaSlicer’ın o yazıcılarda bu filamentlerin malzemesine uygun profili olmadığından, bu filamentler için bir ya da daha fazla yazıcıda profil oluşturulmadı: {names}. Malzemeleri için Ayarlar > Profiller > Gelişmiş ayarlama altından bir temel profil seçin.",
    "Synced {count} filament presets from Spoolman.":
        "Spoolman’dan {count} filament profili eşitlendi.",
    "Setting a printer's spool needs Spoolman as the spool source.":
        "Bir yazıcının makarasını ayarlamak için makara kaynağının Spoolman olması gerekir.",
    "Spooler can only set the spool on a single-extruder Klipper printer.":
        "Spooler yalnızca tek ekstrüderli bir Klipper yazıcısında makarayı ayarlayabilir.",
    "{printer}: no active spool, Moonraker stopped booking usage.":
        "{printer}: etkin makara yok, Moonraker kullanımı kaydetmeyi durdurdu.",
    "{printer} manages its own spools; Spooler only reads them.":
        "{printer} kendi makaralarını yönetiyor; Spooler onları yalnızca okur.",
    "{printer} is paused in a print: Moonraker would book the rest of this print to the new spool. Confirm to change it anyway.":
        "{printer} yazıcısında bir baskı duraklatıldı: Moonraker bu baskının kalanını yeni makaraya kaydeder. Yine de değiştirmek için onaylayın.",
    "{printer} is running a print: Moonraker would book the rest of this print to the new spool. Confirm to change it anyway.":
        "{printer} şu anda baskı yapıyor: Moonraker bu baskının kalanını yeni makaraya kaydeder. Yine de değiştirmek için onaylayın.",
    "Could not set the spool on {printer}: {error}":
        "{printer} yazıcısında makara ayarlanamadı: {error}",
    "That spool isn't in Spoolman, or it is archived.":
        "Bu makara Spoolman’da yok ya da arşivlenmiş.",
    "Spool {spool} set from a scale weight of {grams} g.":
        "{spool} makarası, {grams} g terazi ağırlığına göre ayarlandı.",
    "Spool {spool} archived.":
        "{spool} makarası arşivlendi.",
    "Spool {spool} unarchived.":
        "{spool} makarasının arşivi kaldırıldı.",
    "Spool {spool} marked as dried today.":
        "{spool} makarası bugün kurutuldu olarak işaretlendi.",
    "Spool {spool} has no dried date now.":
        "{spool} makarasının artık kurutma tarihi yok.",
    "Spool {spool} now has {grams} g left.":
        "{spool} makarasında artık {grams} g kaldı.",
    "Spool {spool} moved to {location}.":
        "{spool} makarası {location} konumuna taşındı.",
    "Spooler can only link a spool to a Snapmaker U1 toolhead, an Anycubic Kobra ACE or spool holder slot, an Elegoo CANVAS slot, or a slot of a Bambu or Flashforge printer on Live Link.":
        "Spooler bir makarayı yalnızca bir Snapmaker U1 araç kafasına, bir Anycubic Kobra ACE ya da makara tutucu yuvasına, bir Elegoo CANVAS yuvasına ya da Live Link üzerindeki bir Bambu veya Flashforge yazıcının bir yuvasına bağlayabilir.",
    "Another printer uses this slot name. Give the printers distinct names and refresh.":
        "Bu yuva adını başka bir yazıcı kullanıyor. Yazıcılara farklı adlar verip yenileyin.",
    "That slot isn't on the printer's card now. Refresh and check the slot before trying again.":
        "Bu yuva artık yazıcının kartında yok. Yenileyip yeniden denemeden önce yuvayı kontrol edin.",
    "The booked weight changed. Refresh and check the total before undoing.":
        "Kaydedilen ağırlık değişti. Geri almadan önce yenileyip toplamı kontrol edin.",
    "The spool's location changed. Refresh and check the slot before trying again.":
        "Makaranın konumu değişti. Yenileyip yeniden denemeden önce yuvayı kontrol edin.",
    "Spoolman accepted the link, but other links could not be verified. Refresh and check {slot} in Spoolman.":
        "Spoolman bağlantıyı kabul etti, ancak diğer bağlantılar doğrulanamadı. Yenileyip {slot} yuvasını Spoolman’da kontrol edin.",
    "Spool {spool} isn't linked to {slot}.":
        "{spool} makarası {slot} yuvasına bağlı değil.",
    "Spool {spool} is no longer linked to {slot}.":
        "{spool} makarası artık {slot} yuvasına bağlı değil.",
    "Spool {spool} linked to {slot}.":
        "{spool} makarası {slot} yuvasına bağlandı.",
    "Spool {spool} has no location now.":
        "{spool} makarasının artık bir konumu yok.",
    "Saved the note on spool {spool}.":
        "{spool} makarasının notu kaydedildi.",
    "Spool {spool} has no note now.":
        "{spool} makarasının artık bir notu yok.",
    "Added a spool of {name}.":
        "{name} filamentinden bir makara eklendi.",
    "Added {count} spools of {name}.":
        "{name} filamentinden {count} makara eklendi.",
    "Spooler could not finish that. Check the spool in Spoolman.":
        "Spooler bunu tamamlayamadı. Makarayı Spoolman’da kontrol edin.",
    "Saved spool {spool}, but Spoolman may not have kept its grams left. Check them in Spoolman.":
        "{spool} makarası kaydedildi, ancak Spoolman kalan gramı saklamamış olabilir. Spoolman’da kontrol edin.",
    "This Spoolman can't remove a spool's dried date; Spoolman 0.26 or newer can. Nothing was written; mark it dried again to change the date.":
        "Bu Spoolman bir makaranın kurutma tarihini kaldıramaz; Spoolman 0.26 ya da daha yenisi kaldırabilir. Hiçbir şey yazılmadı; tarihi değiştirmek için makarayı yeniden kurutuldu olarak işaretleyin.",
    "The value for {field} isn't valid; nothing was written.":
        "{field} için değer geçerli değil; hiçbir şey yazılmadı.",
    "Spooler couldn't read Spoolman's version, so it can't tell how this Spoolman saves extra fields. Nothing was written; check the connection and try again.":
        "Spooler Spoolman’ın sürümünü okuyamadı, bu yüzden bu Spoolman’ın ek alanları nasıl kaydettiğini söyleyemiyor. Hiçbir şey yazılmadı; bağlantıyı kontrol edip yeniden deneyin.",
    "This Spoolman can't empty an extra field ({fields}); Spoolman 0.26 or newer can. Nothing was written.":
        "Bu Spoolman bir ek alanı boşaltamaz ({fields}); Spoolman 0.26 ya da daha yenisi boşaltabilir. Hiçbir şey yazılmadı.",
    "Spooler couldn't read the extra fields Spoolman holds, and this Spoolman version replaces all of them on a change. Nothing was written.":
        "Spooler Spoolman’ın tuttuğu ek alanları okuyamadı ve Spoolman’ın bu sürümü bir değişiklikte hepsinin yerine geçiyor. Hiçbir şey yazılmadı.",
    "Saved the filament of spool {spool}, but Spoolman refused the spool: {error}":
        "{spool} makarasının filamenti kaydedildi, ancak Spoolman makarayı reddetti: {error}",
    "Saved spool {spool} and its filament.":
        "{spool} makarası ve filamenti kaydedildi.",
    "Saved spool {spool}.":
        "{spool} makarası kaydedildi.",
    "Spool {spool} had no changes to save.":
        "{spool} makarasında kaydedilecek değişiklik yoktu.",
    "Kept Spoolman's newer value for {fields}: it changed there while you were editing.":
        "{fields} için Spoolman’ın daha yeni değeri korundu: siz düzenlerken orada değişti.",
    "Created filament {filament}, but Spoolman refused the spool: {error}":
        "{filament} filamenti oluşturuldu, ancak Spoolman makarayı reddetti: {error}",
    "Added spool {spool} with the new filament.":
        "Yeni filamentle birlikte {spool} makarası eklendi.",
    "Added spool {spool}.":
        "{spool} makarası eklendi.",
    "Archived spool {spool} carries this RFID tag; unarchive it instead. Nothing was written.":
        "Arşivlenmiş {spool} makarası bu RFID etiketini taşıyor; onun yerine arşivden çıkarın. Hiçbir şey yazılmadı.",
    "Spool {spool} already carries this RFID tag; nothing was written.":
        "{spool} makarası bu RFID etiketini zaten taşıyor; hiçbir şey yazılmadı.",
    "Spoolman's spool field \"tag\" isn't a text field, so the RFID tag can't be stored; nothing was written.":
        "Spoolman’ın makara alanı \"tag\" bir metin alanı değil, bu yüzden RFID etiketi saklanamaz; hiçbir şey yazılmadı.",
    "Added {added} of {count} spools of {name}, then Spoolman refused the next one: {error}":
        "{name} filamentinden {count} makaranın {added} tanesi eklendi, sonra Spoolman sıradakini reddetti: {error}",
    "Opened spool {spool} in Spoolman.":
        "{spool} makarası Spoolman’da açıldı.",
    "Unknown spool action.":
        "Bilinmeyen makara eylemi.",
    "Spool actions need Spoolman as the source.":
        "Makara eylemleri için kaynağın Spoolman olması gerekir.",
    "That preset can't be used for this filament on this printer.":
        "Bu profil, bu yazıcıda bu filament için kullanılamaz.",
    "Spooler couldn't save the preset choice, so nothing changed. Try again.":
        "Spooler profil seçimini kaydedemedi, bu yüzden hiçbir şey değişmedi. Yeniden deneyin.",
    "Spooler couldn't save the Open Filament Database preset choice, so it picks the preset itself. Edit the spool and pick it again with Change under Based on.":
        "Spooler Open Filament Database profil seçimini kaydedemedi, bu yüzden profili kendisi seçiyor. Makarayı düzenleyip Temel alınan altındaki Değiştir ile yeniden seçin.",
    "The Open Filament Database preset can't be used: {why}":
        "Open Filament Database profili kullanılamaz: {why}",
    "Its presets use the Open Filament Database preset on {printers}.":
        "Profilleri, Open Filament Database profilini {printers} yazıcılarında kullanır.",
    "The Open Filament Database preset fits none of your printers, so Spooler picks the preset itself.":
        "Open Filament Database profili yazıcılarınızın hiçbirine uymuyor, bu yüzden profili Spooler kendisi seçiyor.",
    "Choose a spool for slot {slot} to book its weight.":
        "Ağırlığını kaydetmek için {slot} yuvasına bir makara seçin.",
    "No spool chosen.":
        "Makara seçilmedi.",
    "The spool source changed since this list was read; nothing was written. Refresh and try again.":
        "Bu liste okunduğundan beri makara kaynağı değişti; hiçbir şey yazılmadı. Yenileyip yeniden deneyin.",
    "Spoolman may have applied this anyway. Check the spool in Spoolman before you try again.":
        "Spoolman bunu yine de uygulamış olabilir. Yeniden denemeden önce makarayı Spoolman’da kontrol edin.",
    "Created filament {filament}, but Spoolman may have added the spool anyway. Check Spoolman before you try again. ({error})":
        "{filament} filamenti oluşturuldu, ancak Spoolman makarayı yine de eklemiş olabilir. Yeniden denemeden önce Spoolman’ı kontrol edin. ({error})",
    "Added {added} of {count} spools of {name}, but Spoolman may have added the next one anyway. Check Spoolman before you try again. ({error})":
        "{name} filamentinden {count} makaranın {added} tanesi eklendi, ancak Spoolman sıradakini yine de eklemiş olabilir. Yeniden denemeden önce Spoolman’ı kontrol edin. ({error})",
    "Spoolman has the change, but Spooler could not update its history file.":
        "Değişiklik Spoolman’da, ancak Spooler geçmiş dosyasını güncelleyemedi.",
    "This print was recorded for another spool source, or before Spooler noted which Spoolman it belongs to, so Spooler won't book it here. If it is still owed, book it in Spoolman by hand.":
        "Bu baskı başka bir makara kaynağı için ya da Spooler hangi Spoolman’a ait olduğunu not etmeden önce kaydedildi, bu yüzden Spooler onu burada kaydetmez. Hâlâ borç olarak duruyorsa Spoolman’da elle kaydedin.",
    "Undo needs Spoolman 0.18 or newer, which adds grams back in one step without losing use booked meanwhile. Spooler couldn't confirm this Spoolman's version, so nothing changed; adjust the spools in Spoolman by hand.":
        "Geri alma için Spoolman 0.18 ya da daha yenisi gerekir; bu sürüm, bu arada kaydedilen kullanımı kaybetmeden gramı tek adımda geri ekler. Spooler bu Spoolman’ın sürümünü doğrulayamadı, bu yüzden hiçbir şey değişmedi; makaraları Spoolman’da elle düzeltin.",
    "Spooler could not save its booking state ({file}), so it stopped. Rows it was sending are marked for you to check in Spoolman.":
        "Spooler kayıt durumunu ({file}) kaydedemedi, bu yüzden durdu. Gönderdiği satırlar, Spoolman’da kontrol etmeniz için işaretlendi.",
    "Spooler can't tell whether Spoolman applied this. Check the spool in Spoolman, then say which.":
        "Spooler bunun Spoolman’da uygulanıp uygulanmadığını söyleyemiyor. Makarayı Spoolman’da kontrol edin, sonra hangisi olduğunu belirtin.",
    "Other":
        "Diğer",
    "GitHub sent an answer Spooler doesn't understand":
        "GitHub, Spooler’ın anlamadığı bir yanıt gönderdi",
    "No published release found yet":
        "Henüz yayımlanmış bir sürüm bulunamadı",
    "GitHub returned HTTP {code}":
        "GitHub HTTP {code} döndürdü",
    "{slot} {need} but {supply}{tracked}":
        "{slot} {need}, ancak {supply}{tracked}",
    " Swap in spool {spool} ({location}, {grams} g).":
        " {spool} makarasını takın ({location}, {grams} g).",
    " Swap in spool {spool} ({grams} g).":
        " {spool} makarasını takın ({grams} g).",
    "of {matches} matching spools the fullest has {have} and the smallest has {worst}, so make sure the right one is loaded":
        "{matches} eşleşen makaradan en dolusunda {have}, en azında {worst} var; bu yüzden doğru makaranın yüklü olduğundan emin olun",
    "the {count} fullest of {matches} matching spools hold {have} and the {count} smallest hold {worst}, so make sure the right ones are loaded":
        "{matches} eşleşen makaradan en dolu {count} tanesinde toplam {have}, en az {count} tanesinde toplam {worst} var; bu yüzden doğru makaraların yüklü olduğundan emin olun",
    "{slot} {need}; {body}":
        "{slot} {need}; {body}",
    "{slot} {need} ({padded} with the {margin}% margin) and {supply}{tracked}":
        "{slot} {need} (%{margin} güvenlik payıyla {padded}) ve {supply}{tracked}",
    "{slot} {need}, {supply}":
        "{slot} {need}, {supply}",
    "not enough filament loaded in the AMS.":
        "AMS’de yeterli filament yüklü değil.",
    "not enough filament loaded.":
        "yeterli filament yüklü değil.",
    "not enough filament may be loaded in the AMS.":
        "AMS’de yeterli filament yüklü olmayabilir.",
    "not enough filament may be loaded.":
        "yeterli filament yüklü olmayabilir.",
    "also check: ":
        "ayrıca kontrol edin: ",
    "also barely enough: ":
        "ayrıca sınırda yeterli: ",
    "barely enough filament.":
        "filament sınırda yetiyor.",
    "quantity OK.":
        "miktar uygun.",
    "quantity OK for slots {slots}.":
        "{slots} yuvaları için miktar uygun.",
    "no spool found for {slots}, so they weren't checked":
        "{slots} için makara bulunamadı, bu yüzden denetlenmediler",
    "no spool found for {slots}, so it wasn't checked":
        "{slots} için makara bulunamadı, bu yüzden denetlenmedi",
    "Not checked":
        "Denetlenmedi",
    "no spool found for these slots":
        "bu yuvalar için makara bulunamadı",
    "no spool found for this slot":
        "bu yuva için makara bulunamadı",
    "Quantity OK":
        "Miktar uygun",
    "Barely enough":
        "Sınırda yeterli",
    "Not enough":
        "Yeterli değil",
    "Check the spools":
        "Makaraları kontrol edin",
    "Check the spool":
        "Makarayı kontrol edin",
    "{need} needed · matching spools hold {low} to {high}":
        "{need} gerekiyor · eşleşen makaralarda {low} ile {high} arası var",
    "{need} needed · {have} across {count} spools":
        "{need} gerekiyor · {count} makarada toplam {have}",
    "{need} needed · leaves {left}":
        "{need} gerekiyor · {left} kalır",
    "{need} needed · every matching spool has at least {low}":
        "{need} gerekiyor · her eşleşen makarada en az {low} var",
    "{need} needed · {have} left":
        "{need} gerekiyor · {have} kaldı",
    "{count} slots, pooled":
        "{count} yuva, birleştirilmiş",
    "Spooler: no Spoolman address is set up yet, so the filament quantity wasn't checked.":
        "Spooler: henüz bir Spoolman adresi ayarlanmadı, bu yüzden filament miktarı denetlenmedi.",
    "Spooler: couldn't reach {source}, so the filament quantity wasn't checked.":
        "Spooler: {source} adresine ulaşılamadı, bu yüzden filament miktarı denetlenmedi.",
    "Could not write settings to {file}. Check that this folder is writable.":
        "Ayarlar {file} dosyasına yazılamadı. Bu klasörün yazılabilir olduğunu kontrol edin.",
    "{plugin} - Settings & About":
        "{plugin} - Ayarlar ve Hakkında",
    "Opened {plugin}":
        "{plugin} açıldı",
    "Open the {plugin} tab once, then run this again.":
        "{plugin} sekmesini bir kez açın, sonra bunu yeniden çalıştırın.",
    "The selected printer preset has no host address.":
        "Seçili yazıcı profilinin ana makine adresi yok.",
    "OrcaSlicer refused a filament slot change from Spooler's background thread, so keeping the slots synced automatically is off. Use Plugins > Run > Spooler: Keep Slots Synced instead.":
        "OrcaSlicer, Spooler’ın arka plan iş parçacığından gelen filament yuvası değişikliğini reddetti, bu yüzden yuvaları kendiliğinden eşit tutma kapandı. Bunun yerine Eklentiler > Çalıştır > Spooler: Keep Slots Synced’i kullanın.",
    "Stopped keeping the filament slots synced.":
        "Filament yuvalarını eşit tutma durduruldu.",
    "Stopped keeping the filament slots synced automatically until OrcaSlicer restarts. Run this again to keep them synced, or turn the setting off and on to restart it.":
        "OrcaSlicer yeniden başlayana kadar filament yuvaları kendiliğinden eşit tutulmayacak. Eşit tutmaya devam etmek için bunu yeniden çalıştırın ya da yeniden başlatmak için ayarı kapatıp açın.",
    "Keep Slots Synced is already running.":
        "Keep Slots Synced zaten çalışıyor.",
    "Spoolman sent a spool list Spooler doesn't understand":
        "Spoolman, Spooler’ın anlamadığı bir makara listesi gönderdi",
    "Syncing presets needs Spoolman as the source.":
        "Profilleri eşitlemek için kaynağın Spoolman olması gerekir.",
    "Could not read OrcaSlicer's presets.":
        "OrcaSlicer’ın profilleri okunamadı.",
    "Already sending to Spoolman; try again in a moment.":
        "Spoolman’a zaten gönderiliyor; birazdan yeniden deneyin.",
    "Sending needs Spoolman as the source.":
        "Göndermek için kaynağın Spoolman olması gerekir.",
    "Enter a weight between 0 and {max} g.":
        "0 ile {max} g arasında bir ağırlık girin.",
    "Used {grams} g of spool {spool}.":
        "{spool} makarasından {grams} g kullanıldı.",
    "A location is text of at most {max} characters.":
        "Konum en fazla {max} karakterlik bir metindir.",
    "Enter the grams left, from 0 to {max} g.":
        "Kalan gramı girin, 0 ile {max} g arasında.",
    "A note is text of at most {max} characters.":
        "Not en fazla {max} karakterlik bir metindir.",
    "That spool has no filament to copy.":
        "Bu makaranın kopyalanacak filamenti yok.",
    "Add 1 to {max} spools at a time.":
        "Bir seferde 1 ile {max} makara ekleyin.",
    "Could not write the export: {error}":
        "Dışa aktarma yazılamadı: {error}",
    "Spoolman could not be read":
        "Spoolman okunamadı",
    "OrcaSlicer's data folder was not found":
        "OrcaSlicer’ın veri klasörü bulunamadı",
    "Could not read Spoolman.":
        "Spoolman okunamadı.",
    "{text}: {detail}":
        "{text}: {detail}",
    "{text} ({detail})":
        "{text} ({detail})",
    "Spool without a name":
        "Adsız makara",
    "(no name)":
        "(adsız)",
    "Spoolman didn't answer as expected.":
        "Spoolman beklendiği gibi yanıt vermedi.",
    "{name} was removed during a print; its filament use could not be booked.":
        "{name} bir baskı sırasında kaldırıldı; filament kullanımı kaydedilemedi.",
    "Spooler couldn't read the answer.":
        "Spooler yanıtı okuyamadı.",
    "Test the connection successfully before saving.":
        "Kaydetmeden önce bağlantıyı başarıyla test edin.",
    "Auto Bed Levelling":
        "Otomatik tabla seviyeleme",
    "Heating Bed":
        "Tabla ısıtılıyor",
    "Sweeping XY Mech Mode":
        "XY mekanik mod taranıyor",
    "Changing Filament":
        "Filament değiştiriliyor",
    "Paused":
        "Duraklatıldı",
    "Paused: Filament Runout":
        "Duraklatıldı: Filament bitti",
    "Heating Nozzle":
        "Nozul ısıtılıyor",
    "Calibrating Extrusion":
        "Ekstrüzyon kalibre ediliyor",
    "Scanning Bed Surface":
        "Tabla yüzeyi taranıyor",
    "Inspecting First Layer":
        "İlk katman denetleniyor",
    "Identifying Build Plate":
        "Yapı plakası tanımlanıyor",
    "Calibrating Micro Lidar":
        "Mikro lidar kalibre ediliyor",
    "Homing Toolhead":
        "Araç kafası sıfırlanıyor",
    "Cleaning Nozzle Tip":
        "Nozul ucu temizleniyor",
    "Checking Extruder Temperature":
        "Ekstrüder sıcaklığı kontrol ediliyor",
    "Paused by User":
        "Kullanıcı tarafından duraklatıldı",
    "Paused: Front Cover Removed":
        "Duraklatıldı: Ön kapak çıkarıldı",
    "Calibrating Extrusion Flow":
        "Ekstrüzyon akışı kalibre ediliyor",
    "Paused: Nozzle Temperature Fault":
        "Duraklatıldı: Nozul sıcaklığı arızası",
    "Paused: Bed Temperature Fault":
        "Duraklatıldı: Tabla sıcaklığı arızası",
    "Unloading Filament":
        "Filament boşaltılıyor",
    "Paused: Skipped Step":
        "Duraklatıldı: Adım atlandı",
    "Loading Filament":
        "Filament yükleniyor",
    "Calibrating Motor Noise":
        "Motor gürültüsü kalibre ediliyor",
    "Paused: AMS Lost":
        "Duraklatıldı: AMS bağlantısı koptu",
    "Paused: Heat Break Fan":
        "Duraklatıldı: Isı bariyeri fanı",
    "Paused: Chamber Temperature Fault":
        "Duraklatıldı: Hazne sıcaklığı arızası",
    "Cooling Chamber":
        "Hazne soğutuluyor",
    "Paused by G-code":
        "G-code tarafından duraklatıldı",
    "Motor Noise Showoff":
        "Motor gürültüsü gösterimi",
    "Paused: Nozzle Covered":
        "Duraklatıldı: Nozul kaplandı",
    "Paused: Cutter Error":
        "Duraklatıldı: Kesici hatası",
    "Paused: First Layer Error":
        "Duraklatıldı: İlk katman hatası",
    "Paused: Nozzle Clog":
        "Duraklatıldı: Nozul tıkandı",
    "Spooler: {key} in the orca_settings of {name} is not applied: {why}":
        "Spooler: {name} filaminin orca_settings içindeki {key} uygulanmıyor: {why}",
    "Spooler: the {key} field of {name} in Spoolman is not applied: {why}":
        "Spooler: {name} filaminin Spoolman’daki {key} alanı uygulanmıyor: {why}",
    "it is not a setting Spooler applies":
        "Spooler’ın uyguladığı bir ayar değil",
    "the value is not one OrcaSlicer takes for it":
        "değer, OrcaSlicer’ın bunun için kabul ettiği değerlerden biri değil",
    "G-code from Spoolman is turned off in Settings > Presets":
        "Spoolman’dan G-code, Ayarlar > Profiller altında kapalı",
    "the parent preset's G-code could not be read to add to, so the inherited G-code is kept":
        "eklenecek üst profilin G-code’u okunamadı, bu yüzden devralınan G-code korundu",
    "it is not G-code text Spooler takes (text up to 4000 characters)":
        "Spooler’ın kabul ettiği G-code metni değil (en fazla 4000 karakterlik metin)",
    "Spooler: the presets of {name} now run G-code from Spoolman ({key}).":
        "Spooler: {name} profilleri artık Spoolman’dan G-code çalıştırıyor ({key}).",
    "Spooler: {name} has preset changes waiting for you. Open Spooler to save them to Spoolman or skip them.":
        "Spooler: {name} için sizi bekleyen profil değişiklikleri var. Spoolman’a kaydetmek ya da atlamak için Spooler’ı açın.",
    "Also sent them to {n} other colours of {group}: {names}.":
        "{group} grubunun {n} başka rengine de gönderildi: {names}.",
    "Not sent to {names}: Spoolman could not be read or changed for them; see the log.":
        "{names} için gönderilmedi: onlar için Spoolman okunamadı ya da değiştirilemedi; günlüğe bakın.",
    "Spooler: some filament settings in this project differ from Spoolman. Open the Spooler tab and choose Review changes to see them; nothing changes until you apply.":
        "Spooler: bu projedeki bazı filament ayarları Spoolman’dan farklı. Görmek için Spooler sekmesini açıp Değişiklikleri incele’yi seçin; siz uygulayana kadar hiçbir şey değişmez.",
}
