# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""The Python-worded texts in French, by their English text. Data only, merged into i18n's table; its own file keeps
each module under Orca Cloud's 150 kB per file. Formal "vous"; terms follow OrcaSlicer's French translation (bobine,
emplacement, profil, filament, plateau, buse, imprimante). French spacing uses U+00A0 (no-break space) before : ; ? !
and inside « »: the page font has no U+202F."""

TEXT_FR: dict[str, str] = {
    "Spooler could not open its page.":
        "Spooler n’a pas pu ouvrir sa page.",
    "Set up Spooler":
        "Configurer Spooler",
    "Connect Spoolman":
        "Connecter Spoolman",
    "Spooler reads your spools from Spoolman, a small inventory server on your network. Type the address you open it at.":
        "Spooler lit vos bobines dans Spoolman, un petit serveur d’inventaire sur votre réseau. Saisissez l’adresse à laquelle vous l’ouvrez.",
    "Spoolman address":
        "Adresse de Spoolman",
    "Spooler checks it in the next step.":
        "Spooler la vérifie à l’étape suivante.",
    "Check Spoolman":
        "Vérifier Spoolman",
    "Spooler asks Spoolman for its version. Nothing is changed in Spoolman.":
        "Spooler demande sa version à Spoolman. Rien n’est modifié dans Spoolman.",
    "Spoolman answers at {url}":
        "Spoolman répond à {url}",
    "Spoolman version {version}":
        "Spoolman version {version}",
    "Printers":
        "Imprimantes",
    "U1 Control and Kobra Control run the Snapmaker U1 and the Anycubic Kobra from OrcaSlicer. With one of them, Spooler shows its printer's slots and spool links, and that plugin shows Spooler's stock.":
        "U1 Control et Kobra Control pilotent la Snapmaker U1 et l’Anycubic Kobra depuis OrcaSlicer. Avec l’un d’eux, Spooler affiche les emplacements et les liens de bobines de son imprimante, et ce plugin affiche le stock de Spooler.",
    "Other printers":
        "Autres imprimantes",
    "Spooler also reads printers on your network from your printer presets' addresses: Klipper (Moonraker), Elegoo CANVAS, Anycubic in LAN mode, PrusaLink and OctoPrint. Check them, or add one, in Spooler's Printer tab.":
        "Spooler lit aussi les imprimantes de votre réseau à partir des adresses de vos profils d’imprimante\u00a0: Klipper (Moonraker), Elegoo CANVAS, Anycubic en mode LAN, PrusaLink et OctoPrint. Vérifiez-les, ou ajoutez-en une, dans l’onglet Imprimante de Spooler.",
    "All set":
        "Tout est prêt",
    "Your spools show in the Spooler tab. Change any of this later in Settings, or run this guide again from Plugins > Run.":
        "Vos bobines s’affichent dans l’onglet Spooler. Modifiez tout cela plus tard dans les paramètres, ou relancez ce guide depuis Plugins > Exécuter.",
    "Type Spoolman's address, like http://192.0.2.10:7912.":
        "Saisissez l’adresse de Spoolman, par exemple http://192.0.2.10:7912.",
    "Could not save the settings.":
        "Impossible d’enregistrer les paramètres.",
    "Opened Spooler's setup guide.":
        "Guide de configuration de Spooler ouvert.",
    "Spooler's setup guide is already open.":
        "Le guide de configuration de Spooler est déjà ouvert.",
    "Copy diagnostics":
        "Copier le diagnostic",
    "The log is at {path}.":
        "Le journal se trouve dans {path}.",
    "Spoolman refused to add the Use with field ({error}); nothing was written.":
        "Spoolman a refusé d’ajouter le champ Use with ({error})\u00a0; rien n’a été écrit.",
    "Signed in ({region})":
        "Connecté ({region})",
    "Signed in as {user} ({region})":
        "Connecté en tant que {user} ({region})",
    "Global":
        "International",
    "China":
        "Chine",
    "slot {n} ({name})":
        "emplacement {n} ({name})",
    "slots {n} ({name})":
        "emplacements {n} ({name})",
    "needs {grams} of filament":
        "nécessite {grams} de filament",
    "need {grams} of filament together":
        "nécessitent {grams} de filament au total",
    "the spool has {have}":
        "la bobine en a {have}",
    "the {count} spools have {have} between them":
        "les {count} bobines en ont {have} à elles toutes",
    " (only {matches} of {pool} matching spools are in {source})":
        " (seulement {matches} des {pool} bobines correspondantes sont dans {source})",
    "slot {n}":
        "emplacement {n}",
    "slots {n}":
        "emplacements {n}",
    "Slot {n}":
        "Emplacement {n}",
    "Slots {n}":
        "Emplacements {n}",
    "{name} ({slots}) has no drying date.":
        "{name} ({slots}) n’a pas de date de séchage.",
    "{name} ({slots}) was last dried {days} day ago.":
        "{name} ({slots}) a été séché il y a {days} jour.",
    "{name} ({slots}) was last dried {days} days ago.":
        "{name} ({slots}) a été séché il y a {days} jours.",
    "About {cost} of filament.":
        "Environ {cost} de filament.",
    "Loaded {count} filament slot(s) from the printer. OrcaSlicer doesn't let plugins set slot colours, so a slot keeps its old colour until you pick its filament in the dropdown.":
        "{count} emplacement(s) de filament chargé(s) depuis l’imprimante. OrcaSlicer ne permet pas aux plugins de définir la couleur des emplacements\u00a0: un emplacement garde son ancienne couleur jusqu’à ce que vous choisissiez son filament dans la liste déroulante.",
    " No Spoolman filament matched slot(s) {slots}.":
        " Aucun filament Spoolman ne correspond à l’emplacement ou aux emplacements {slots}.",
    " Could not change slot(s) {slots}.":
        " Impossible de modifier l’emplacement ou les emplacements {slots}.",
    "Spooler: {spool} is down to {grams} g":
        "Spooler\u00a0: il ne reste que {grams} g sur {spool}",
    "Bambu blocked the request (HTTP 403)":
        "Bambu a bloqué la requête (HTTP 403)",
    "Bambu Cloud returned an error (HTTP {code})":
        "Bambu Cloud a renvoyé une erreur (HTTP {code})",
    "Bambu Cloud didn't sign you in":
        "Bambu Cloud ne vous a pas connecté",
    "Bambu Cloud didn't accept your sign-in":
        "Bambu Cloud n’a pas accepté votre connexion",
    "Bambu Cloud sent a reply Spooler doesn't understand":
        "Bambu Cloud a envoyé une réponse que Spooler ne comprend pas",
    "Signed in, but Spooler could not save the sign-in to {folder}":
        "Connecté, mais Spooler n’a pas pu enregistrer la connexion dans {folder}",
    "Enter your Bambu email and password":
        "Saisissez votre e-mail et votre mot de passe Bambu",
    "Your sign-in timed out. Enter your email and password again":
        "Votre connexion a expiré. Saisissez à nouveau votre e-mail et votre mot de passe",
    "Enter your Bambu Lab verification code":
        "Saisissez votre code de vérification Bambu Lab",
    "Signed out":
        "Déconnecté",
    "Sign-in expired":
        "Connexion expirée",
    "Your Bambu sign-in has expired":
        "Votre connexion Bambu a expiré",
    "Another OrcaSlicer window is booking right now. Try again in a moment.":
        "Une autre fenêtre d’OrcaSlicer est en train d’imputer. Réessayez dans un instant.",
    "Spooler couldn't remove your saved Bambu sign-in.":
        "Spooler n’a pas pu supprimer votre connexion Bambu enregistrée.",
    "Your saved Bambu sign-in is unreadable":
        "Votre connexion Bambu enregistrée est illisible",
    "Open Settings and sign in to Bambu Cloud.":
        "Ouvrez les paramètres et connectez-vous à Bambu Cloud.",
    "The spool source kept changing while loading; refresh to try again.":
        "La source des bobines a changé pendant le chargement\u00a0; actualisez pour réessayer.",
    "{printer} now books its usage to spool {spool}.":
        "{printer} impute désormais sa consommation à la bobine {spool}.",
    "Spoolman refused it (HTTP {code})":
        "Spoolman l’a refusé (HTTP {code})",
    "Spoolman isn't answering at {url}. Is it running?":
        "Spoolman ne répond pas à {url}. Est-il en marche\u00a0?",
    "Spoolman at {url} took too long to answer.":
        "Spoolman à {url} a mis trop de temps à répondre.",
    "{url} wasn't found on your network.":
        "{url} est introuvable sur votre réseau.",
    "Spooler couldn't reach Spoolman at {url}.":
        "Spooler n’a pas pu joindre Spoolman à {url}.",
    "Spoolman at {url} answered with an error (HTTP {code}).":
        "Spoolman à {url} a répondu par une erreur (HTTP {code}).",
    "Could not reach {who} ({reason})":
        "Impossible de joindre {who} ({reason})",
    "the connection was refused":
        "la connexion a été refusée",
    "it took too long to answer":
        "la réponse a pris trop de temps",
    "its address wasn't found":
        "son adresse est introuvable",
    "no connection":
        "pas de connexion",
    "Spooler couldn't read Spoolman's version, so it can't tell whether changing the dried date would erase this spool's other extra fields. Nothing was written; check the connection and try again.":
        "Spooler n’a pas pu lire la version de Spoolman et ne peut donc pas savoir si modifier la date de séchage effacerait les autres champs supplémentaires de cette bobine. Rien n’a été écrit\u00a0; vérifiez la connexion et réessayez.",
    "Spooler couldn't read this spool's extra fields, and this Spoolman version replaces all of them on a change. Nothing was written.":
        "Spooler n’a pas pu lire les champs supplémentaires de cette bobine, et cette version de Spoolman les remplace tous à chaque modification. Rien n’a été écrit.",
    "Could not open {url}.":
        "Impossible d’ouvrir {url}.",
    "Saved {path}":
        "{path} enregistré",
    "No web browser could be launched. Open this address yourself:\n{url}":
        "Aucun navigateur web n’a pu être lancé. Ouvrez vous-même cette adresse\u00a0:\n{url}",
    "Could not open the browser: {error}":
        "Impossible d’ouvrir le navigateur\u00a0: {error}",
    ".":
        ".",
    ", ":
        ", ",
    " and ":
        " et ",
    "Spooler: {text}":
        "Spooler\u00a0: {text}",
    " (+{count} more, see the log)":
        " (+{count} de plus, voir le journal)",
    "The Spoolman address must start with http:// or https://.":
        "L’adresse de Spoolman doit commencer par http:// ou https://.",
    "No Spoolman URL configured yet":
        "Aucune URL Spoolman configurée pour l’instant",
    "No Spoolman URL configured yet - click Settings to set one.":
        "Aucune URL Spoolman configurée pour l’instant - cliquez sur Paramètres pour en définir une.",
    "{url} answered, but not like Spoolman does":
        "{url} a répondu, mais pas comme Spoolman",
    "No OrcaSlicer user folder accepted the presets":
        "Aucun dossier utilisateur d’OrcaSlicer n’a accepté les profils",
    "The spool source changed in Settings while this ran, so Spooler stopped before writing anything more. Try again.":
        "La source des bobines a changé dans les paramètres pendant l’opération\u00a0: Spooler s’est arrêté avant d’écrire quoi que ce soit d’autre. Réessayez.",
    "Spoolman is not the spool source.":
        "Spoolman n’est pas la source des bobines.",
    "Open a Spooler preset in OrcaSlicer's filament settings and change it first.":
        "Ouvrez d’abord un profil Spooler dans les paramètres de filament d’OrcaSlicer et modifiez-le.",
    "Spoolman refused to add the OrcaSlicer preset field ({error}); nothing was written.":
        "Spoolman a refusé d’ajouter le champ de profil OrcaSlicer ({error})\u00a0; rien n’a été écrit.",
    "That preset is no longer one of this spool's. Refresh, then send it again.":
        "Ce profil ne fait plus partie de ceux de cette bobine. Actualisez, puis envoyez-le à nouveau.",
    "Select a printer in OrcaSlicer first, then send again.":
        "Sélectionnez d’abord une imprimante dans OrcaSlicer, puis envoyez à nouveau.",
    "{name} can't be compared with a Spooler preset for this printer; nothing was sent.":
        "{name} ne peut pas être comparé à un profil Spooler pour cette imprimante\u00a0; rien n’a été envoyé.",
    "{name} has no unsaved changes, and its saved settings match Spoolman: nothing to send.":
        "{name} n’a pas de modification non enregistrée, et ses réglages enregistrés correspondent à Spoolman\u00a0: rien à envoyer.",
    "{name} is linked to this spool only, and Spoolman keeps settings on the filament every spool of it shares; nothing was sent. Save your changes in the preset itself, or link the filament instead.":
        "{name} est lié à cette bobine seulement, et Spoolman garde les réglages sur le filament que partagent toutes ses bobines\u00a0; rien n’a été envoyé. Enregistrez vos modifications dans le profil lui-même, ou liez plutôt le filament.",
    "{name} has no unsaved changes to send.":
        "{name} n’a pas de modification non enregistrée à envoyer.",
    "{name} is no longer a Spooler preset. Refresh, then send it again.":
        "{name} n’est plus un profil Spooler. Actualisez, puis envoyez-le à nouveau.",
    "The {field} field of {name}'s filament isn't a JSON object; fix it in Spoolman, then send again.":
        "Le champ {field} du filament de {name} n’est pas un objet JSON\u00a0; corrigez-le dans Spoolman, puis envoyez à nouveau.",
    "The {field} field of {name}'s filament changed in Spoolman and isn't a JSON object now; fix it in Spoolman, then send again.":
        "Le champ {field} du filament de {name} a changé dans Spoolman et n’est plus un objet JSON\u00a0; corrigez-le dans Spoolman, puis envoyez à nouveau.",
    "Spooler: {name} has new calibrated values. Open Spooler to save them to Spoolman or skip them.":
        "Spooler\u00a0: {name} a de nouvelles valeurs calibrées. Ouvrez Spooler pour les enregistrer dans Spoolman ou les ignorer.",
    "Sent {settings} to Spoolman for {name}.":
        "Envoyé à Spoolman pour {name}\u00a0: {settings}.",
    "Kept Spoolman's newer value for {settings}: the preset now has it, and your change stays unsaved; send again to use yours, or discard it.":
        "Valeur plus récente de Spoolman conservée pour {settings}\u00a0: le profil l’a maintenant, et votre modification reste non enregistrée\u00a0; envoyez à nouveau pour utiliser la vôtre, ou abandonnez-la.",
    "Not sent: {settings}. Spoolman's {field} field holds only calibration settings; colour, vendor, material and name come from its own fields.":
        "Non envoyé\u00a0: {settings}. Le champ {field} de Spoolman ne contient que des réglages de calibration\u00a0; la couleur, le fabricant, le matériau et le nom viennent de ses propres champs.",
    "The presets were not rebuilt: {error}":
        "Les profils n’ont pas été reconstruits\u00a0: {error}",
    "The filament presets were not rebuilt: {error}":
        "Les profils de filament n’ont pas été reconstruits\u00a0: {error}",
    "The filament presets could not be updated: {error}":
        "Les profils de filament n’ont pas pu être mis à jour\u00a0: {error}",
    "No preset was made on one or more printers for these filaments, as OrcaSlicer has no preset of their material there: {names}. Pick a base preset for their material in Settings > Presets > Advanced tuning.":
        "Aucun profil n’a été créé sur une ou plusieurs imprimantes pour ces filaments, car OrcaSlicer n’y a aucun profil de leur matériau\u00a0: {names}. Choisissez un profil de base pour leur matériau dans Paramètres > Profils > Réglage avancé.",
    "Synced {count} filament presets from Spoolman.":
        "{count} profils de filament synchronisés depuis Spoolman.",
    "Setting a printer's spool needs Spoolman as the spool source.":
        "Définir la bobine d’une imprimante nécessite Spoolman comme source des bobines.",
    "Spooler can only set the spool on a single-extruder Klipper printer.":
        "Spooler ne peut définir la bobine que sur une imprimante Klipper à un seul extrudeur.",
    "{printer}: no active spool, Moonraker stopped booking usage.":
        "{printer}\u00a0: aucune bobine active, Moonraker a cessé d’imputer la consommation.",
    "{printer} manages its own spools; Spooler only reads them.":
        "{printer} gère ses propres bobines\u00a0; Spooler ne fait que les lire.",
    "{printer} is paused in a print: Moonraker would book the rest of this print to the new spool. Confirm to change it anyway.":
        "{printer} est en pause pendant une impression\u00a0: Moonraker imputerait le reste de cette impression à la nouvelle bobine. Confirmez pour la changer quand même.",
    "{printer} is running a print: Moonraker would book the rest of this print to the new spool. Confirm to change it anyway.":
        "{printer} est en train d’imprimer\u00a0: Moonraker imputerait le reste de cette impression à la nouvelle bobine. Confirmez pour la changer quand même.",
    "Could not set the spool on {printer}: {error}":
        "Impossible de définir la bobine sur {printer}\u00a0: {error}",
    "That spool isn't in Spoolman, or it is archived.":
        "Cette bobine n’est pas dans Spoolman, ou elle est archivée.",
    "Spool {spool} set from a scale weight of {grams} g.":
        "Bobine {spool} définie à partir d’une pesée de {grams} g.",
    "Spool {spool} archived.":
        "Bobine {spool} archivée.",
    "Spool {spool} unarchived.":
        "Bobine {spool} désarchivée.",
    "Spool {spool} marked as dried today.":
        "Bobine {spool} marquée comme séchée aujourd’hui.",
    "Spool {spool} has no dried date now.":
        "La bobine {spool} n’a plus de date de séchage.",
    "Spool {spool} now has {grams} g left.":
        "Il reste maintenant {grams} g sur la bobine {spool}.",
    "Spool {spool} moved to {location}.":
        "Bobine {spool} déplacée vers {location}.",
    "Spooler can only link a spool to a Snapmaker U1 toolhead, an Anycubic Kobra ACE or spool holder slot, an Elegoo CANVAS slot, or a slot of a Bambu or Flashforge printer on Live Link.":
        "Spooler ne peut lier une bobine qu’à une tête d’outil de Snapmaker U1, à un emplacement d’ACE ou de support de bobine d’Anycubic Kobra, à un emplacement d’Elegoo CANVAS, ou à un emplacement d’une imprimante Bambu ou Flashforge en Live Link.",
    "Another printer uses this slot name. Give the printers distinct names and refresh.":
        "Une autre imprimante utilise ce nom d’emplacement. Donnez des noms distincts aux imprimantes et actualisez.",
    "That slot isn't on the printer's card now. Refresh and check the slot before trying again.":
        "Cet emplacement n’est plus sur la fiche de l’imprimante. Actualisez et vérifiez l’emplacement avant de réessayer.",
    "The booked weight changed. Refresh and check the total before undoing.":
        "Le poids imputé a changé. Actualisez et vérifiez le total avant d’annuler.",
    "The spool's location changed. Refresh and check the slot before trying again.":
        "L’emplacement de la bobine a changé. Actualisez et vérifiez l’emplacement avant de réessayer.",
    "Spoolman accepted the link, but other links could not be verified. Refresh and check {slot} in Spoolman.":
        "Spoolman a accepté le lien, mais d’autres liens n’ont pas pu être vérifiés. Actualisez et vérifiez {slot} dans Spoolman.",
    "Spool {spool} isn't linked to {slot}.":
        "La bobine {spool} n’est pas liée à {slot}.",
    "Spool {spool} is no longer linked to {slot}.":
        "La bobine {spool} n’est plus liée à {slot}.",
    "Spool {spool} linked to {slot}.":
        "Bobine {spool} liée à {slot}.",
    "Spool {spool} has no location now.":
        "La bobine {spool} n’a plus d’emplacement.",
    "Saved the note on spool {spool}.":
        "Note enregistrée sur la bobine {spool}.",
    "Spool {spool} has no note now.":
        "La bobine {spool} n’a plus de note.",
    "Added a spool of {name}.":
        "Une bobine de {name} ajoutée.",
    "Added {count} spools of {name}.":
        "{count} bobines de {name} ajoutées.",
    "Spooler could not finish that. Check the spool in Spoolman.":
        "Spooler n’a pas pu terminer cette opération. Vérifiez la bobine dans Spoolman.",
    "Saved spool {spool}, but Spoolman may not have kept its grams left. Check them in Spoolman.":
        "Bobine {spool} enregistrée, mais Spoolman n’a peut-être pas conservé ses grammes restants. Vérifiez-les dans Spoolman.",
    "This Spoolman can't remove a spool's dried date; Spoolman 0.26 or newer can. Nothing was written; mark it dried again to change the date.":
        "Ce Spoolman ne peut pas supprimer la date de séchage d’une bobine\u00a0; Spoolman 0.26 ou plus récent le peut. Rien n’a été écrit\u00a0; marquez-la à nouveau comme séchée pour changer la date.",
    "The value for {field} isn't valid; nothing was written.":
        "La valeur de {field} n’est pas valide\u00a0; rien n’a été écrit.",
    "Spooler couldn't read Spoolman's version, so it can't tell how this Spoolman saves extra fields. Nothing was written; check the connection and try again.":
        "Spooler n’a pas pu lire la version de Spoolman et ne peut donc pas savoir comment ce Spoolman enregistre les champs supplémentaires. Rien n’a été écrit\u00a0; vérifiez la connexion et réessayez.",
    "This Spoolman can't empty an extra field ({fields}); Spoolman 0.26 or newer can. Nothing was written.":
        "Ce Spoolman ne peut pas vider un champ supplémentaire ({fields})\u00a0; Spoolman 0.26 ou plus récent le peut. Rien n’a été écrit.",
    "Spooler couldn't read the extra fields Spoolman holds, and this Spoolman version replaces all of them on a change. Nothing was written.":
        "Spooler n’a pas pu lire les champs supplémentaires que contient Spoolman, et cette version de Spoolman les remplace tous à chaque modification. Rien n’a été écrit.",
    "Saved the filament of spool {spool}, but Spoolman refused the spool: {error}":
        "Filament de la bobine {spool} enregistré, mais Spoolman a refusé la bobine\u00a0: {error}",
    "Saved spool {spool} and its filament.":
        "Bobine {spool} et son filament enregistrés.",
    "Saved spool {spool}.":
        "Bobine {spool} enregistrée.",
    "Spool {spool} had no changes to save.":
        "La bobine {spool} n’avait aucune modification à enregistrer.",
    "Kept Spoolman's newer value for {fields}: it changed there while you were editing.":
        "Valeur plus récente de Spoolman conservée pour {fields}\u00a0: elle y a changé pendant votre modification.",
    "Created filament {filament}, but Spoolman refused the spool: {error}":
        "Filament {filament} créé, mais Spoolman a refusé la bobine\u00a0: {error}",
    "Added spool {spool} with the new filament.":
        "Bobine {spool} ajoutée avec le nouveau filament.",
    "Added spool {spool}.":
        "Bobine {spool} ajoutée.",
    "Archived spool {spool} carries this RFID tag; unarchive it instead. Nothing was written.":
        "La bobine archivée {spool} porte cette étiquette RFID\u00a0; désarchivez-la plutôt. Rien n’a été écrit.",
    "Spool {spool} already carries this RFID tag; nothing was written.":
        "La bobine {spool} porte déjà cette étiquette RFID\u00a0; rien n’a été écrit.",
    "Spoolman's spool field \"tag\" isn't a text field, so the RFID tag can't be stored; nothing was written.":
        "Le champ de bobine «\u00a0tag\u00a0» de Spoolman n’est pas un champ texte\u00a0: l’étiquette RFID ne peut pas être enregistrée\u00a0; rien n’a été écrit.",
    "Added {added} of {count} spools of {name}, then Spoolman refused the next one: {error}":
        "{added} bobines de {name} ajoutées sur {count}, puis Spoolman a refusé la suivante\u00a0: {error}",
    "Opened spool {spool} in Spoolman.":
        "Bobine {spool} ouverte dans Spoolman.",
    "Unknown spool action.":
        "Action sur la bobine inconnue.",
    "Spool actions need Spoolman as the source.":
        "Les actions sur les bobines nécessitent Spoolman comme source.",
    "That preset can't be used for this filament on this printer.":
        "Ce profil ne peut pas être utilisé pour ce filament sur cette imprimante.",
    "Spooler couldn't save the preset choice, so nothing changed. Try again.":
        "Spooler n’a pas pu enregistrer le choix du profil\u00a0: rien n’a changé. Réessayez.",
    "Spooler couldn't save the Open Filament Database preset choice, so it picks the preset itself. Edit the spool and pick it again with Change under Based on.":
        "Spooler n’a pas pu enregistrer le choix du profil de l’Open Filament Database\u00a0: il choisit donc le profil lui-même. Modifiez la bobine et choisissez-le à nouveau avec Modifier sous Basé sur.",
    "The Open Filament Database preset can't be used: {why}":
        "Le profil de l’Open Filament Database ne peut pas être utilisé\u00a0: {why}",
    "Its presets use the Open Filament Database preset on {printers}.":
        "Ses profils utilisent le profil de l’Open Filament Database sur {printers}.",
    "The Open Filament Database preset fits none of your printers, so Spooler picks the preset itself.":
        "Le profil de l’Open Filament Database ne convient à aucune de vos imprimantes\u00a0: Spooler choisit donc le profil lui-même.",
    "Choose a spool for slot {slot} to book its weight.":
        "Choisissez une bobine pour l’emplacement {slot} afin d’imputer son poids.",
    "No spool chosen.":
        "Aucune bobine choisie.",
    "The spool source changed since this list was read; nothing was written. Refresh and try again.":
        "La source des bobines a changé depuis la lecture de cette liste\u00a0; rien n’a été écrit. Actualisez et réessayez.",
    "Spoolman may have applied this anyway. Check the spool in Spoolman before you try again.":
        "Spoolman a peut-être quand même appliqué cette modification. Vérifiez la bobine dans Spoolman avant de réessayer.",
    "Created filament {filament}, but Spoolman may have added the spool anyway. Check Spoolman before you try again. ({error})":
        "Filament {filament} créé, mais Spoolman a peut-être quand même ajouté la bobine. Vérifiez Spoolman avant de réessayer. ({error})",
    "Added {added} of {count} spools of {name}, but Spoolman may have added the next one anyway. Check Spoolman before you try again. ({error})":
        "{added} bobines de {name} ajoutées sur {count}, mais Spoolman a peut-être quand même ajouté la suivante. Vérifiez Spoolman avant de réessayer. ({error})",
    "Spoolman has the change, but Spooler could not update its history file.":
        "Spoolman a la modification, mais Spooler n’a pas pu mettre à jour son fichier d’historique.",
    "This print was recorded for another spool source, or before Spooler noted which Spoolman it belongs to, so Spooler won't book it here. If it is still owed, book it in Spoolman by hand.":
        "Cette impression a été enregistrée pour une autre source de bobines, ou avant que Spooler note à quel Spoolman elle appartient\u00a0: Spooler ne l’imputera donc pas ici. Si elle est encore due, imputez-la à la main dans Spoolman.",
    "Undo needs Spoolman 0.18 or newer, which adds grams back in one step without losing use booked meanwhile. Spooler couldn't confirm this Spoolman's version, so nothing changed; adjust the spools in Spoolman by hand.":
        "Annuler nécessite Spoolman 0.18 ou plus récent, qui rajoute les grammes en une étape sans perdre la consommation imputée entre-temps. Spooler n’a pas pu confirmer la version de ce Spoolman\u00a0: rien n’a changé\u00a0; ajustez les bobines à la main dans Spoolman.",
    "Spooler could not save its booking state ({file}), so it stopped. Rows it was sending are marked for you to check in Spoolman.":
        "Spooler n’a pas pu enregistrer l’état de ses imputations ({file})\u00a0: il s’est donc arrêté. Les lignes qu’il envoyait sont marquées pour que vous les vérifiiez dans Spoolman.",
    "Spooler can't tell whether Spoolman applied this. Check the spool in Spoolman, then say which.":
        "Spooler ne peut pas savoir si Spoolman a appliqué cette opération. Vérifiez la bobine dans Spoolman, puis indiquez ce qu’il en est.",
    "Other":
        "Autre",
    "GitHub sent an answer Spooler doesn't understand":
        "GitHub a envoyé une réponse que Spooler ne comprend pas",
    "No published release found yet":
        "Aucune version publiée pour l’instant",
    "GitHub returned HTTP {code}":
        "GitHub a renvoyé HTTP {code}",
    "{slot} {need} but {supply}{tracked}":
        "{slot} {need}, mais {supply}{tracked}",
    " Swap in spool {spool} ({location}, {grams} g).":
        " Mettez plutôt la bobine {spool} ({location}, {grams} g).",
    " Swap in spool {spool} ({grams} g).":
        " Mettez plutôt la bobine {spool} ({grams} g).",
    "of {matches} matching spools the fullest has {have} and the smallest has {worst}, so make sure the right one is loaded":
        "sur {matches} bobines correspondantes, la plus pleine en a {have} et la moins pleine {worst}\u00a0: assurez-vous que la bonne est chargée",
    "the {count} fullest of {matches} matching spools hold {have} and the {count} smallest hold {worst}, so make sure the right ones are loaded":
        "les {count} plus pleines des {matches} bobines correspondantes en ont {have} et les {count} moins pleines {worst}\u00a0: assurez-vous que les bonnes sont chargées",
    "{slot} {need}; {body}":
        "{slot} {need}\u00a0; {body}",
    "{slot} {need} ({padded} with the {margin}% margin) and {supply}{tracked}":
        "{slot} {need} ({padded} avec la marge de {margin}\u00a0%) et {supply}{tracked}",
    "{slot} {need}, {supply}":
        "{slot} {need}, {supply}",
    "not enough filament loaded in the AMS.":
        "pas assez de filament chargé dans l’AMS.",
    "not enough filament loaded.":
        "pas assez de filament chargé.",
    "not enough filament may be loaded in the AMS.":
        "il se peut qu’il n’y ait pas assez de filament chargé dans l’AMS.",
    "not enough filament may be loaded.":
        "il se peut qu’il n’y ait pas assez de filament chargé.",
    "also check: ":
        "à vérifier aussi\u00a0: ",
    "also barely enough: ":
        "tout juste suffisant aussi\u00a0: ",
    "barely enough filament.":
        "filament tout juste suffisant.",
    "quantity OK.":
        "quantité suffisante.",
    "quantity OK for slots {slots}.":
        "quantité suffisante pour les emplacements {slots}.",
    "no spool found for {slots}, so they weren't checked":
        "{slots}\u00a0: aucune bobine trouvée, ils n’ont donc pas été vérifiés",
    "no spool found for {slots}, so it wasn't checked":
        "{slots}\u00a0: aucune bobine trouvée, il n’a donc pas été vérifié",
    "Not checked":
        "Non vérifié",
    "no spool found for these slots":
        "aucune bobine trouvée pour ces emplacements",
    "no spool found for this slot":
        "aucune bobine trouvée pour cet emplacement",
    "Quantity OK":
        "Quantité suffisante",
    "Barely enough":
        "Tout juste suffisant",
    "Not enough":
        "Insuffisant",
    "Check the spools":
        "Vérifiez les bobines",
    "Check the spool":
        "Vérifiez la bobine",
    "{need} needed · matching spools hold {low} to {high}":
        "{need} nécessaires · les bobines correspondantes en ont de {low} à {high}",
    "{need} needed · {have} across {count} spools":
        "{need} nécessaires · {have} sur {count} bobines",
    "{need} needed · leaves {left}":
        "{need} nécessaires · reste {left}",
    "{need} needed · every matching spool has at least {low}":
        "{need} nécessaires · chaque bobine correspondante en a au moins {low}",
    "{need} needed · {have} left":
        "{need} nécessaires · {have} restants",
    "{count} slots, pooled":
        "{count} emplacements, regroupés",
    "Spooler: no Spoolman address is set up yet, so the filament quantity wasn't checked.":
        "Spooler\u00a0: aucune adresse Spoolman n’est encore configurée, la quantité de filament n’a donc pas été vérifiée.",
    "Spooler: couldn't reach {source}, so the filament quantity wasn't checked.":
        "Spooler\u00a0: impossible de joindre {source}, la quantité de filament n’a donc pas été vérifiée.",
    "Could not write settings to {file}. Check that this folder is writable.":
        "Impossible d’écrire les paramètres dans {file}. Vérifiez que ce dossier est accessible en écriture.",
    "{plugin} - Settings & About":
        "{plugin} - Paramètres et À propos",
    "Opened {plugin}":
        "{plugin} ouvert",
    "Open the {plugin} tab once, then run this again.":
        "Ouvrez une fois l’onglet {plugin}, puis relancez cette commande.",
    "The selected printer preset has no host address.":
        "Le profil d’imprimante sélectionné n’a pas d’adresse d’hôte.",
    "OrcaSlicer refused a filament slot change from Spooler's background thread, so keeping the slots synced automatically is off. Use Plugins > Run > Spooler: Keep Slots Synced instead.":
        "OrcaSlicer a refusé un changement d’emplacement de filament venant du fil d’arrière-plan de Spooler\u00a0: la synchronisation automatique des emplacements est donc désactivée. Utilisez plutôt Plugins > Exécuter > Spooler: Keep Slots Synced.",
    "Stopped keeping the filament slots synced.":
        "Synchronisation des emplacements de filament arrêtée.",
    "Stopped keeping the filament slots synced automatically until OrcaSlicer restarts. Run this again to keep them synced, or turn the setting off and on to restart it.":
        "Synchronisation automatique des emplacements de filament arrêtée jusqu’au redémarrage d’OrcaSlicer. Relancez cette commande pour les garder synchronisés, ou désactivez puis réactivez le réglage pour la redémarrer.",
    "Keep Slots Synced is already running.":
        "Keep Slots Synced est déjà en cours.",
    "Spoolman sent a spool list Spooler doesn't understand":
        "Spoolman a envoyé une liste de bobines que Spooler ne comprend pas",
    "Syncing presets needs Spoolman as the source.":
        "La synchronisation des profils nécessite Spoolman comme source.",
    "Could not read OrcaSlicer's presets.":
        "Impossible de lire les profils d’OrcaSlicer.",
    "Already sending to Spoolman; try again in a moment.":
        "Envoi à Spoolman déjà en cours\u00a0; réessayez dans un instant.",
    "Sending needs Spoolman as the source.":
        "L’envoi nécessite Spoolman comme source.",
    "Enter a weight between 0 and {max} g.":
        "Saisissez un poids entre 0 et {max} g.",
    "Used {grams} g of spool {spool}.":
        "{grams} g utilisés sur la bobine {spool}.",
    "A location is text of at most {max} characters.":
        "Un emplacement est un texte de {max} caractères au plus.",
    "Enter the grams left, from 0 to {max} g.":
        "Saisissez les grammes restants, de 0 à {max} g.",
    "A note is text of at most {max} characters.":
        "Une note est un texte de {max} caractères au plus.",
    "That spool has no filament to copy.":
        "Cette bobine n’a pas de filament à copier.",
    "Add 1 to {max} spools at a time.":
        "Ajoutez de 1 à {max} bobines à la fois.",
    "Could not write the export: {error}":
        "Impossible d’écrire l’export\u00a0: {error}",
    "Spoolman could not be read":
        "Spoolman n’a pas pu être lu",
    "OrcaSlicer's data folder was not found":
        "Le dossier de données d’OrcaSlicer est introuvable",
    "Could not read Spoolman.":
        "Impossible de lire Spoolman.",
    "{text}: {detail}":
        "{text}\u00a0: {detail}",
    "{text} ({detail})":
        "{text} ({detail})",
    "Spool without a name":
        "Bobine sans nom",
    "(no name)":
        "(sans nom)",
    "Spoolman didn't answer as expected.":
        "Spoolman n’a pas répondu comme prévu.",
    "{name} was removed during a print; its filament use could not be booked.":
        "{name} a été retirée pendant une impression\u00a0; sa consommation de filament n’a pas pu être imputée.",
    "Spooler couldn't read the answer.":
        "Spooler n’a pas pu lire la réponse.",
    "Test the connection successfully before saving.":
        "Testez la connexion avec succès avant d’enregistrer.",
    "Auto Bed Levelling":
        "Nivellement automatique du plateau",
    "Heating Bed":
        "Chauffage du plateau",
    "Sweeping XY Mech Mode":
        "Balayage XY en mode mécanique",
    "Changing Filament":
        "Changement de filament",
    "Paused":
        "En pause",
    "Paused: Filament Runout":
        "En pause\u00a0: fin de filament",
    "Heating Nozzle":
        "Chauffage de la buse",
    "Calibrating Extrusion":
        "Calibration de l’extrusion",
    "Scanning Bed Surface":
        "Analyse de la surface du plateau",
    "Inspecting First Layer":
        "Inspection de la première couche",
    "Identifying Build Plate":
        "Identification du plateau d’impression",
    "Calibrating Micro Lidar":
        "Calibration du Micro Lidar",
    "Homing Toolhead":
        "Mise à l’origine de la tête",
    "Cleaning Nozzle Tip":
        "Nettoyage de la pointe de la buse",
    "Checking Extruder Temperature":
        "Vérification de la température de l’extrudeur",
    "Paused by User":
        "Mise en pause par l’utilisateur",
    "Paused: Front Cover Removed":
        "En pause\u00a0: capot avant retiré",
    "Calibrating Extrusion Flow":
        "Calibration du débit d’extrusion",
    "Paused: Nozzle Temperature Fault":
        "En pause\u00a0: défaut de température de la buse",
    "Paused: Bed Temperature Fault":
        "En pause\u00a0: défaut de température du plateau",
    "Unloading Filament":
        "Déchargement du filament",
    "Paused: Skipped Step":
        "En pause\u00a0: pas sautés",
    "Loading Filament":
        "Chargement du filament",
    "Calibrating Motor Noise":
        "Calibration du bruit des moteurs",
    "Paused: AMS Lost":
        "En pause\u00a0: AMS perdu",
    "Paused: Heat Break Fan":
        "En pause\u00a0: ventilateur du heatbreak",
    "Paused: Chamber Temperature Fault":
        "En pause\u00a0: défaut de température de la chambre",
    "Cooling Chamber":
        "Refroidissement de la chambre",
    "Paused by G-code":
        "Mise en pause par le G-code",
    "Motor Noise Showoff":
        "Démonstration du bruit des moteurs",
    "Paused: Nozzle Covered":
        "En pause\u00a0: buse couverte",
    "Paused: Cutter Error":
        "En pause\u00a0: erreur du coupe-filament",
    "Paused: First Layer Error":
        "En pause\u00a0: erreur de première couche",
    "Paused: Nozzle Clog":
        "En pause\u00a0: buse bouchée",
    "Spooler: {key} in the orca_settings of {name} is not applied: {why}":
        "Spooler\u00a0: {key} dans les orca_settings de {name} n’est pas appliqué\u00a0: {why}",
    "Spooler: the {key} field of {name} in Spoolman is not applied: {why}":
        "Spooler\u00a0: le champ {key} de {name} dans Spoolman n’est pas appliqué\u00a0: {why}",
    "it is not a setting Spooler applies":
        "ce n’est pas un réglage que Spooler applique",
    "the value is not one OrcaSlicer takes for it":
        "la valeur n’est pas acceptée par OrcaSlicer pour ce réglage",
    "G-code from Spoolman is turned off in Settings > Presets":
        "le G-code depuis Spoolman est désactivé dans Paramètres > Profils",
    "the parent preset's G-code could not be read to add to, so the inherited G-code is kept":
        "le G-code du profil parent n’a pas pu être lu pour y ajouter, le G-code hérité est donc conservé",
    "it is not G-code text Spooler takes (text up to 4000 characters)":
        "ce n’est pas un texte G-code que Spooler accepte (texte de 4000 caractères au plus)",
    "Spooler: the presets of {name} now run G-code from Spoolman ({key}).":
        "Spooler\u00a0: les profils de {name} exécutent maintenant du G-code depuis Spoolman ({key}).",
    "Spooler: {name} has preset changes waiting for you. Open Spooler to save them to Spoolman or skip them.":
        "Spooler\u00a0: {name} a des modifications de profil en attente. Ouvrez Spooler pour les enregistrer dans Spoolman ou les ignorer.",
    "Also sent them to {n} other colours of {group}: {names}.":
        "Également envoyé à {n} autres couleurs de {group}\u00a0: {names}.",
    "Not sent to {names}: Spoolman could not be read or changed for them; see the log.":
        "Non envoyé à {names}\u00a0: Spoolman n’a pas pu être lu ou modifié pour ceux-ci\u00a0; voir le journal.",
    "Spooler: some filament settings in this project differ from Spoolman. Open the Spooler tab and choose Review changes to see them; nothing changes until you apply.":
        "Spooler\u00a0: certains réglages de filament de ce projet diffèrent de Spoolman. Ouvrez l’onglet Spooler et choisissez Examiner les modifications pour les voir\u00a0; rien ne change tant que vous n’appliquez pas.",
}
