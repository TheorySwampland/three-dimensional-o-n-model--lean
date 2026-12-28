module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Finite

/-! A common ratio threshold for all admissible trials. The threshold
for averaging the magnetic cost is fixed before either the old panel
or the gap is chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Scale Grid

variable {ν : State} {α C : ℝ} {J : ℕ} {d : Rate}

private theorem room_for_panel (h : Growth ν α C) (a : Reserve α J)
    (hκ : 4 * d.α ≤ tolerance α) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} (t : Grid ν R N), t.Matches a C i →
      343 ≤ N ∧ 4 * d.α ≤ tolerance t.α ∧
        4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4) := by
  filter_upwards [eventually_ge_atTop 343,
    eventually_magnetic h.pos C (panelConstant α C J) J] with N hn hp R i t hm
  rw [hm.growth,hm.constant,hm.steps]
  exact ⟨hn,hκ,hp⟩

theorem raw_of_quarter (h : Growth ν α C) (a : Reserve α J) (hκ : 4 * d.α ≤ tolerance α)
    (hs : a.rawQuarter h.free C d) : a.raw h.free C d := by
  filter_upwards [room_for_panel h a hκ, hs] with N hp he
  intro R i c D t g hm hw hr
  obtain ⟨hn,hk,hroom⟩ := hp t hm
  exact t.estimate_of_quarter g h.free hw hn hk hroom (he t g hm hw hr)

theorem finite_of_quarter (h : Growth ν α C) (a : Reserve α J) (hκ : 4 * d.α ≤ tolerance α)
    (l : ℕ) (hs : a.finiteQuarter ν C d l) : a.finite ν C d l := by
  filter_upwards [room_for_panel h a hκ, hs] with N hp he
  intro n B i M δ m g t G k u hb hr hu hm hw hM hR
  obtain ⟨hn,hk,hroom⟩ := hp t hm
  exact t.finiteEstimate_of_quarter g G k u hb hw hn hk hroom
    (he g t G k u hb hr hu hm hw hM hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
