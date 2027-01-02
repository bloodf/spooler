<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/spooler-hero-dark-pt-BR.png">
    <img alt="Spooler: Seu estoque do Spoolman dentro do OrcaSlicer, com o que resta em cada bobina." src="assets/readme/spooler-hero-light-pt-BR.png" width="100%">
  </picture>
</p>

<h1 align="center">🧵 Spooler</h1>
<p align="center"><b>Seu estoque do Spoolman dentro do OrcaSlicer, com o que resta em cada bobina.</b><br><sub>Um plugin do OrcaSlicer · by bloodf</sub></p>

<p align="center">
  <a href="https://cloud.orcaslicer.com/p/50c35dcbd6f3"><img alt="Instalar pelo Orca Cloud" src="https://img.shields.io/badge/Orca_Cloud-Instalar-a3247a?style=for-the-badge"></a>
  <a href="https://github.com/bloodf/spooler/releases/latest"><img alt="Última versão" src="https://img.shields.io/github/v/release/bloodf/spooler?style=for-the-badge&color=a3247a"></a>
  <img alt="OrcaSlicer 2.5+" src="https://img.shields.io/badge/OrcaSlicer-2.5%2B-555?style=for-the-badge">
  <a href="LICENSE"><img alt="Licença GPL-3.0-only" src="https://img.shields.io/badge/license-GPL--3.0--only-555?style=for-the-badge"></a>
</p>

<p align="center">
  <a href="#-instalação">Instalação</a> · <a href="#-recursos">Recursos</a> · <a href="#-como-usar">Como usar</a> · <a href="#-perguntas-frequentes">Perguntas</a> · <a href="README.md">English</a>
</p>

## ✨ O que faz

O Spooler lê suas bobinas do [Spoolman](https://github.com/Donkie/Spoolman) e as lista em uma aba dentro do OrcaSlicer, cada uma com material, cor, local e gramas restantes. Todo filamento com bobina em estoque vira um perfil de filamento do OrcaSlicer para cada uma das suas impressoras, já na cor certa. A aba Impressora mostra qual bobina está em cada cabeça, trilha ou slot do AMS, e depois de fatiar o Spooler compara o que a mesa precisa com o que resta.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/spooler-screen-spools-dark-pt-BR.png">
    <img alt="A aba Bobinas: doze bobinas com material, estado e gramas restantes, e o detalhe de uma bobina de PETG com 640 g que dura cerca de 7,1 semanas" src="assets/readme/spooler-screen-spools-light-pt-BR.png" width="100%">
  </picture>
</p>

## 📦 Instalação

Abra o [Spooler no Orca Cloud](https://cloud.orcaslicer.com/p/50c35dcbd6f3) e assine. Depois, no OrcaSlicer, abra **Plugins** (Windows e Linux: a setinha ▾ ao lado de **File**, no canto superior esquerdo da janela do OrcaSlicer; macOS: **File > Plugins** na barra de menus no topo da tela), clique em **Refresh** e marque **Activate**. As atualizações chegam do mesmo jeito.

Por arquivo:

1. Baixe `spooler_any.whl` da [última versão](https://github.com/bloodf/spooler/releases/latest). É o mesmo arquivo no Windows, no macOS e no Linux.
2. No OrcaSlicer, abra **Plugins** (como acima) **> Install local plugin** e escolha o arquivo. Se você instalou um `spooler_any.py` antigo à mão, remova-o antes.
3. Marque **Activate** no Spooler. Uma aba **Spooler** aparece na barra superior.

| Requisito | Detalhe |
|---|---|
| OrcaSlicer | 2.5.0 ou mais novo, pelas APIs de perfis para plugins |
| Uma origem de bobinas | Um servidor [Spoolman](https://github.com/Donkie/Spoolman) acessível, ou uma conta Bambu Cloud (só leitura, experimental) |
| Impressoras | Opcional. São lidas Klipper/Moonraker, Snapmaker U1, Anycubic em modo LAN, Elegoo Centauri Carbon e Centauri Carbon 2, Bambu Lab em modo LAN, Flashforge, PrusaLink e OctoPrint |
| Sistema | Windows, macOS ou Linux |

[docs/install.md](docs/install.md) mostra cada passo com uma figura (em inglês).

O Spooler é um fork do [Spoolio](https://github.com/danm1989/spoolio-orcaslicer), de Dan J Moore, que acrescenta um guia de configuração, perfis por filamento e impressora, os slots das impressoras, o lançamento de uso e estatísticas. É um projeto independente, sem vínculo com Spoolman, OrcaSlicer, Snapmaker, Sovol, Anycubic, Elegoo ou Bambu Lab e sem o endosso deles.

## 🧰 Recursos

<table>
  <tr>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-01-stock-pt-BR.png" alt="A lista de bobinas: material, selos de estado e gramas restantes de cada bobina" width="100%">
      <p><b>Todas as bobinas em uma lista</b><br>Material, cor, local e gramas restantes, lidos do Spoolman e atualizados em um ou dois segundos.</p>
    </td>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-02-presets-pt-BR.png" alt="O passo do guia de configuração sobre os perfis: um por filamento e impressora, em Perfis do usuário" width="100%">
      <p><b>O estoque vira perfis de filamento</b><br>Um perfil por filamento e impressora em Perfis do usuário, na cor do filamento e com as temperaturas dele.</p>
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-03-slots-pt-BR.png" alt="A aba Impressora: as quatro cabeças de uma Snapmaker U1, cada uma com sua bobina e os gramas restantes" width="100%">
      <p><b>O que há em cada slot</b><br>Cabeças, trilhas e slots do AMS relacionados às suas bobinas, com o perfil que cada um recebe.</p>
    </td>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-04-check-pt-BR.png" alt="O painel Esta placa: dois slots com filamento suficiente e um com 32 g a menos" width="100%">
      <p><b>Uma conferência a cada fatiamento</b><br>O que a mesa precisa contra o que resta, com um aviso que fica na tela quando uma bobina não dá conta.</p>
    </td>
  </tr>
</table>

| | Recurso | O que você tem |
|---|---|---|
| | Perfis por impressora | Cada perfil é uma cópia independente do perfil mais próximo que o OrcaSlicer já tem para aquela impressora (atualizada em **Sincronizar perfis**) e soma cor, fabricante, temperaturas de bico e mesa, densidade, diâmetro e custo do Spoolman. Exemplo: `3D Procer PLA Pérola @Snapmaker U1`. |
| | Ajustes calibrados | Um campo JSON `orca_settings` no filamento do Spoolman, por impressora ou `*` para todas, mais os campos de calibração no formulário de filamento do Spoolman: **Flow ratio**, **Pressure advance** e **Max volumetric speed**, além de avanço de pressão adaptativo (ligado, medições, pontes) e comprimento e velocidades de retração quando você liga Ajustes > Perfis > **Mais campos de calibração no Spoolman**. |
| | As edições voltam | Altere um perfil do Spooler no OrcaSlicer e ele é enviado ao Spoolman em alguns segundos, ou na hora com **Enviar ao Spoolman** nos detalhes da bobina. |
| | Busca e filtros | A busca encontra nome, local, lote e comentário, e `#12` acha a bobina 12. Filtros de material e cor, agrupamento, ordenação e **Cor mais próxima**, que lista as 12 bobinas mais parecidas. |
| | Ações da bobina | **Atualizar peso** (pela balança, pelas gramas restantes ou pelas gramas usadas), **Mover**, **Nota** e, em **Mais**: **Marcar como secada hoje**, **Adicionar bobina deste filamento** (de 1 a 20) e **Arquivar**; **Editar** e **Abrir no Spoolman** no cabeçalho do detalhe. |
| | Detalhe da bobina | O que resta, quanto tempo dura, as impressões que usaram a bobina, gramas e custo lançados e o uso por semana nas últimas 8 semanas. |
| | Estoque baixo | Um aviso quando a bobina cruza o seu limite (100 g por padrão) e o selo **Usar primeiro** na bobina aberta mais antiga de um filamento. |
| | Lembrete de secagem | Há quantos dias a bobina foi secada, em âmbar depois dos dias definidos por material: PETG 30, TPU 14, PA 7, PVA 7, PC 14. |
| | Slots na mesa | **Plugins > Run > Spooler: Load Printer Filaments** coloca o perfil de cada slot na mesa. **Keep Slots Synced** repete isso quando uma bobina muda. |
| | Lançamento de uso | Com o Spoolman, os gramas que a impressão usou em um Live Link Bambu, Flashforge, PrusaLink, OctoPrint ou em uma impressora Klipper são lançados na bobina de cada slot: **Perguntar antes de lançar**, **Lançar automaticamente** ou **Não acompanhar**. |
| | Atualizar projeto pelo Spoolman | Um projeto antigo guarda o preço, a densidade e a temperatura de amolecimento dos filamentos de quando foi salvo. **Atualizar projeto pelo Spoolman**, na aba Bobinas, mostra o valor de cada slot ao lado do valor do Spoolman (uma mistura fixa recebe o preço e a densidade ponderados pela proporção de cada filamento e a menor temperatura de amolecimento; uma mistura em gradiente mantém preço e densidade), e **Salvar cópia atualizada** grava um novo `.3mf` alterando só os ajustes escolhidos. Os **Reparos de exibição** opcionais restauram a amostra de um filamento multicor a partir do Spoolman e dão um nome legível a um perfil do Spooler salvo dentro do projeto, mantendo os ajustes do projeto. O projeto aberto nunca é gravado. **Comparar projetos abertos com o Spoolman**, nos Ajustes, mostra um aviso quando um projeto aberto difere. |
| | Estatísticas | Uso, custo e histórico de impressões, filamento perdido em suportes, purga e falhas, o valor na prateleira e **Exportar para CSV**. |
| | Funciona com o U1 Control | Os dois plugins escolhem o mesmo perfil para uma cabeça, e o U1 Control lança o filamento usado na U1. |

O [guia do usuário](docs/guide.md) (em inglês) tem todos os ajustes, as chaves aceitas em `orca_settings` e os limites.

<a id="-como-usar"></a>

## 🛠️ Como usar

1. Na primeira vez, o guia de configuração abre em uma janela própria quando o OrcaSlicer carrega o Spooler. Dá para abri-lo de novo em **Plugins > Run > Spooler: Setup guide** ou em **Abrir o guia de configuração**, nos Ajustes.
2. Em **Conectar o Spoolman**, informe o endereço do Spoolman, por exemplo `http://raspberrypi.local:7912`, e clique em **Avançar**. A etapa seguinte, **Verificar o Spoolman**, pergunta a versão ao Spoolman e mostra se ele respondeu; nada é alterado no Spoolman.
3. Aceite os pedidos de permissão. O OrcaSlicer pergunta na primeira vez que o Spooler acessa o Spoolman ou uma impressora e na primeira vez que grava perfis. Conceder acesso total uma vez evita as repetições.
4. Siga por **Impressoras** e **Outras impressoras** até **Tudo pronto** e clique em **Concluir** (**Pular configuração** fecha o guia em qualquer etapa). A aba **Bobinas** lista o seu estoque.
5. No seletor de filamento da barra lateral, escolha um filamento em **Perfis do usuário**. O slot fica na cor do filamento.
6. Abra a aba **Impressora**. As impressoras cujo perfil tem endereço de host já estão lá. Para uma Bambu, clique em **Adicionar impressora** e em **Live Link**.
7. Rode **Plugins > Run > Spooler: Load Printer Filaments** para colocar na mesa o que a impressora tem carregado.
8. Para ser avisado antes de imprimir, ligue **Spooler Filament Check** nos ajustes de processo, em **Others > Slicing Pipeline Plugin**. O resultado aparece como aviso e em **Esta placa**, na aba Impressora.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/spooler-screen-setup-dark-pt-BR.png">
    <img alt="Uma versão anterior do guia de configuração: o campo do endereço do Spoolman, o botão Testar e a resposta Conectado: Spoolman v0.27.1" src="assets/readme/spooler-screen-setup-light-pt-BR.png" width="100%">
  </picture>
</p>

Como cada impressora é lida:

| Impressora | O que o Spooler mostra | Configuração |
|---|---|---|
| Snapmaker U1 | Quatro cabeças, relacionadas pelo id da bobina, senão pela etiqueta RFID, senão por fabricante, material e cor | Endereço de host no perfil da impressora |
| Klipper com AFC, Happy Hare ou outra ferramenta que grave `lane_data` | Todas as trilhas, relacionadas pelo id da bobina, senão por fabricante, material e cor | Endereço de host no perfil da impressora |
| Klipper de um extrusor, por exemplo Sovol SV06 | A bobina ativa do Moonraker, com **Trocar bobina** e **Limpar** | Endereço de host no perfil da impressora |
| Anycubic Kobra X e outras Anycubic | Slots do ACE e a bobina externa, relacionados por material e cor | Modo LAN ligado, endereço IP no campo de host do perfil da impressora |
| Elegoo Centauri Carbon 2 | Slots do CANVAS, relacionados por marca, material e cor ou atribuídos com **Atribuir bobina**; sem CANVAS, um slot do suporte de carretel atribuído com **Atribuir bobina**; progresso da impressão | Endereço IP no campo de host do perfil da impressora e depois o código de acesso no card dela |
| Elegoo Centauri Carbon com o firmware da Elegoo (ainda não testada numa impressora real) | O mesmo | Endereço IP no campo de host do perfil da impressora |
| Bambu Lab | Slots do AMS e a bobina externa como a impressora informa; uma bobina sem etiqueta RFID pode ser atribuída a um slot à mão | **Live Link** com endereço IP e código de acesso, modo LAN ligado |
| Flashforge Creator 5 Pro, AD5X, Adventurer 5M e 5M Pro | Cabeças ou slots da estação de material com material e cor, o slot imprimindo agora e o progresso da impressão; a bobina de cada slot é atribuída à mão | **Live Link** com endereço IP, número de série e código de verificação (modo só LAN ligado) |
| PrusaLink, OctoPrint | Progresso da impressão; cabeças atribuídas à mão | **Live Link** com a senha da impressora ou uma chave de aplicativo |

## 🔒 Privacidade e segurança

O Spooler não tem telemetria nem conta. Ele fala com os servidores que você indicar, e o OrcaSlicer pergunta antes de ele acessar um endereço novo.

| Onde | O que o Spooler lê | O que o Spooler grava |
|---|---|---|
| Seu servidor Spoolman | Bobinas, filamentos, locais e a versão do servidor | Os campos extras de que precisa (`orca_settings`, `dried`, os campos de calibração (mais seis só se você ligar Ajustes > Perfis > Mais campos de calibração no Spoolman) e `tag`, `use_with` e `orca_filament_preset` quando você usa bobinas RFID ou vínculos de perfil; nunca apaga um campo), as edições de perfil que você envia, as ações que você faz nas bobinas e o que salva em Adicionar bobina e Editar bobina (atribuir uma bobina a um slot define o local dela) e os gramas lançados |
| Suas impressoras, na rede local | Relatórios de estado pelo Moonraker (com chave de API, se ele exigir login), PrusaLink, OctoPrint, pela API LAN da Flashforge (porta 8898; o número de série e o código de verificação só vão para a impressora), pelo modo LAN da Anycubic, pelos protocolos da Elegoo Centauri Carbon e pelo Live Link Bambu | Só a bobina ativa do Moonraker, quando você usa **Trocar bobina** ou **Limpar** |
| Open Filament Database, se você permitir | Uma lista comunitária e gratuita de perfis de filamento em `api.openfilamentdatabase.org`, só depois de você clicar em **Buscar um perfil da comunidade** em Adicionar bobina. Nada sobre suas bobinas ou impressoras é enviado | Nada. Revogue em Ajustes > Perfis |
| Bambu Cloud, se você escolher | Sua biblioteca de filamentos | Nada. O token de acesso fica no seu computador, a senha nunca |
| GitHub | O número da última versão, ao verificar atualizações | Nada |
| Seu computador | Os perfis do OrcaSlicer e o uso de filamento da mesa fatiada | Os perfis dele na pasta de usuário do OrcaSlicer, e ajustes, log, histórico, exportações CSV e cópias atualizadas de projetos em `<pasta de dados do OrcaSlicer>/spooler/` |

Os códigos e chaves de acesso das impressoras ficam nessa pasta e só vão para a própria impressora. As conexões com impressoras Bambu e Anycubic usam certificados autoassinados: o Spooler confia no certificado de uma impressora na primeira conexão e recusa um certificado diferente depois, até você escolher **Impressora substituída – confiar no novo certificado** no cartão dela. As conexões com impressoras Elegoo não são criptografadas, então o código de acesso da Centauri Carbon 2 trafega em texto puro na sua rede. O carrinho de recompra abre uma busca do filamento no seu navegador, só quando você clica. O Spooler não baixa código nem inicia programas. [SECURITY.md](SECURITY.md) (em inglês) tem a lista completa e como relatar um problema.

## ❓ Perguntas frequentes

<details>
<summary>Funciona sem o Spoolman?</summary>

Sim, com o Bambu Cloud como origem. É só leitura e usa o serviço não oficial da Bambu, então não há ações nas bobinas nem lançamento de uso, e o acesso expira de tempos em tempos.
</details>

<details>
<summary>Por que as cores dos slots não mudaram depois do Load Printer Filaments?</summary>

O OrcaSlicer não dá aos plugins um jeito de mudar a cor de um slot, então a ação define os perfis certos e deixa as cores como estavam. Escolha o filamento no seletor do slot, ou use o Sync filaments do próprio OrcaSlicer, para definir a cor.
</details>

<details>
<summary>Cliquei em Save em um perfil do Spooler. Por que ele parou de acompanhar o Spoolman?</summary>

O OrcaSlicer não consegue salvar por cima de um perfil que pertence a um plugin, então Save cria uma cópia separada com um nome novo: o OrcaSlicer sugere o nome do próprio perfil do Spooler e o recusa ("The name cannot be the same as a preset alias name"), então digite outro. O Spooler mostra os ajustes de calibração alterados nessa cópia, o antigo e o novo, e pergunta antes de salvá-los no Spoolman (em Ajustes ele pode salvar automaticamente ou nunca); depois de salvos, o perfil do Spooler os recebe na próxima recriação. Não é preciso salvar no OrcaSlicer para manter uma calibração: taxa de fluxo, avanço de pressão e velocidade volumétrica máxima alteradas num perfil do Spooler e deixadas sem salvar esperam no mesmo aviso. Para alterar um perfil e mantê-lo acompanhando o Spoolman, edite-o e use <b>Enviar ao Spoolman</b> nos detalhes da bobina. Para manter um perfil seu já ajustado, vincule-o à bobina (veja abaixo).
</details>

<details>
<summary>Qual perfil o Enviar ao Spoolman envia?</summary>

O que você escolhe em <b>Perfil do OrcaSlicer</b> nos detalhes da bobina, nunca o último perfil aberto. Se esse perfil estiver aberto nos ajustes de filamento do OrcaSlicer com edições não salvas, elas são enviadas. Sem edições, um perfil do Spooler não tem nada novo (os ajustes salvos vêm do Spoolman) e o Spooler avisa; para um perfil seu vinculado, são enviados os ajustes salvos que diferem dos do Spooler. Cor, fabricante, material e nome são alterados no Spoolman.
</details>

<details>
<summary>Uma bobina pode usar um perfil de filamento meu, já ajustado, em vez do do Spooler?</summary>

Pode. Em Editar bobina, escolha-o em <b>Perfil do OrcaSlicer</b>, para a bobina ou para o filamento (todas as bobinas dele). O Spooler guarda o nome num campo extra de texto do Spoolman, <code>orca_filament_preset</code>, que você também pode preencher no próprio Spoolman: o nome exato do perfil, na bobina ou no filamento (o da bobina prevalece). O Spooler então não cria perfil para essa bobina e escolhe o seu onde escolheria o dele, nas impressoras com que o seu perfil é compatível; nas outras, a bobina mantém o perfil do Spooler. Para uma impressora que não está selecionada, o Spooler segue a lista de impressoras compatíveis do perfil, então um perfil limitado só por uma condição, ou que lista só uma cópia sua de um perfil de impressora, é usado nela só enquanto ela estiver selecionada. O U1 Control e o Kobra Control leem o mesmo campo.
</details>

<details>
<summary>Por que a lista não atualiza ao vivo atrás do meu proxy reverso?</summary>

As atualizações ao vivo usam o WebSocket do Spoolman em <code>/api/v1/spool</code>. O proxy precisa repassar os cabeçalhos <code>Upgrade</code> e <code>Connection</code>; no nginx, <code>proxy_set_header Upgrade $http_upgrade; proxy_set_header Connection "upgrade";</code>. Sem isso a lista ainda é relida a cada 30 segundos (Configurações: de 10 a 300 segundos, ou desligado).
</details>

<details>
<summary>Quais impressões o Spooler lança no Spoolman?</summary>

As impressões Bambu pelo Live Link. As de Klipper, Flashforge, PrusaLink e OctoPrint sempre pedem confirmação, e as de Klipper só quando a integração do próprio Moonraker com o Spoolman não está configurada, para nada contar duas vezes. A Snapmaker U1 é lançada pelo U1 Control. As impressões da Anycubic Kobra são lançadas pelo Kobra Control, não pelo Spooler; o Spooler as mostra no histórico. As impressões das duas Elegoo Centauri Carbon com o firmware da Elegoo não são lançadas.
</details>

<details>
<summary>Por que Estatísticas e o histórico da bobina estão vazios depois de instalar?</summary>

Eles são montados com o que o Spooler lançou, então começam vazios e se enchem conforme as impressões são lançadas.
</details>

<details>
<summary>Por que vejo uma aba Spooler e uma aba U1 Control?</summary>

Cada plugin tem a sua aba. O U1 Control controla a Snapmaker U1 e vincula bobinas às cabeças dela; o Spooler mostra todo o seu estoque e o que lê de cada impressora.
</details>

## 🌍 Idiomas

Inglês, português do Brasil, espanhol, alemão, chinês simplificado, polonês, russo, francês e turco. A página segue o idioma do OrcaSlicer, e Ajustes > **Idioma** muda isso.

## 🧩 Mais plugins do bloodf

| | Plugin | O que faz | |
|:-:|---|---|---|
| <img src="https://raw.githubusercontent.com/bloodf/orca_organizer/main/assets/orca-cloud/orca_organizer-tile.png" alt="Ícone do Organizer" width="40"> | 🧩 [Organizer](https://github.com/bloodf/orca_organizer) | Organize as peças pelo contorno real e encha a mesa com mais cópias. | [Instalar](https://cloud.orcaslicer.com/p/5bf381fd42d4) |
| <img src="https://raw.githubusercontent.com/bloodf/embedder/main/assets/orca-cloud/embedder-tile.png" alt="Ícone do Embedder" width="40"> | 🧲 [Embedder](https://github.com/bloodf/embedder) | Bolsos para ímãs e NFC, com a pausa na camada certa. | [Instalar](https://cloud.orcaslicer.com/p/58222d4f9e52) |
| <img src="https://raw.githubusercontent.com/bloodf/orca_print_calculator/main/assets/orca-cloud/orca_print_calculator-tile.png" alt="Ícone do Print Calculator" width="40"> | 💰 [Print Calculator](https://github.com/bloodf/orca_print_calculator) | Preço de cada mesa: filamento, energia, mão de obra, taxas e margem. | [Instalar](https://cloud.orcaslicer.com/p/521c07cf6de2) |
| <img src="assets/orca-cloud/spooler-tile.png" alt="Ícone do Spooler" width="40"> | 🧵 **Spooler** · você está aqui | Seu estoque do Spoolman dentro do OrcaSlicer, com o que resta em cada bobina. | |
| <img src="https://raw.githubusercontent.com/bloodf/kobracontrol/main/assets/orca-cloud/kobracontrol-tile.png" alt="Ícone do Kobra Control" width="40"> | 🟣 [Kobra Control](https://github.com/bloodf/kobracontrol) | Controle a Anycubic Kobra X pelo OrcaSlicer na sua rede. | [Instalar](https://cloud.orcaslicer.com/p/59c786285255) |
| <img src="https://raw.githubusercontent.com/bloodf/u1control/main/assets/orca-cloud/u1control-tile.png" alt="Ícone do U1 Control" width="40"> | 🔵 [U1 Control](https://github.com/bloodf/u1control) | Controle a Snapmaker U1 pelo OrcaSlicer: cabeças, câmera, arquivos. | [Instalar](https://cloud.orcaslicer.com/p/55b8c347d443) |
| <img src="https://raw.githubusercontent.com/bloodf/flashforgecontrol/main/assets/orca-cloud/flashforgecontrol-tile.png" alt="Ícone do Flashforge Control" width="40"> | 🟠 [Flashforge Control](https://github.com/bloodf/flashforgecontrol) | Acompanhe impressões, temperaturas e filamentos de uma Flashforge pela rede local. | [Instalar](https://cloud.orcaslicer.com/p/56f58e9e5a45) |
| <img src="https://raw.githubusercontent.com/bloodf/crealitycontrol/main/assets/orca-cloud/crealitycontrol-tile.png" alt="Ícone do Creality Control" width="40"> | 🟢 [Creality Control](https://github.com/bloodf/crealitycontrol) | Acompanhe impressões na Creality e confira o CFS em firmwares compatíveis. | [Instalar](https://cloud.orcaslicer.com/p/5074c5e93708) |

Cada plugin funciona sozinho.

## 🤝 Contribuir

Relatos de bugs, dados de impressoras e pull requests são bem-vindos: [relate um bug](https://github.com/bloodf/spooler/issues/new?template=bug_report.yml) ou [peça um recurso](https://github.com/bloodf/spooler/issues/new?template=feature_request.yml). [CONTRIBUTING.md](CONTRIBUTING.md) cobre a preparação, os testes e o build, [docs/](docs/) tem um [roteiro do código](docs/how-it-works.md) e as [notas de versão para mantenedores](docs/release.md), e [NOTICE.md](NOTICE.md) lista os créditos. Esses documentos estão em inglês. Todos que participam seguem o [código de conduta](CODE_OF_CONDUCT.md).

## 📄 Licença

GPL-3.0-only. Veja [LICENSE](LICENSE).

Ao redistribuir código, preserve os avisos exigidos pela licença. Identifique e date as alterações e forneça o código-fonte correspondente quando exigido. Isso também vale para adaptações com IA. Se a ideia inspirou um trabalho independente, agradeço o crédito “Inspirado no [Spooler](https://github.com/bloodf/spooler), de bloodf”. O crédito por inspiração é voluntário. Veja [AGENTS.md](AGENTS.md).

<p align="center"><sub>by bloodf</sub></p>
