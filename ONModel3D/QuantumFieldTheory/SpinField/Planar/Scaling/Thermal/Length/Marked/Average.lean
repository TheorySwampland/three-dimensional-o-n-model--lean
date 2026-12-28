module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

/-! Two independent far magnetic legs and one ordinary bridge
give a uniform reflected square. The charge decay exponent need
only be strictly less than the volume dimension. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter NonGaussian StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open FirstZero.Return (Tail)
open Return (Schedule middle Family)
open Marked.Geometry (remote mem_remote)
open Collision.Fusion (A B)

variable {α ρ C : ℝ}

private theorem norm_remote {x : Site} {R : ℕ} (hx : x ∈ remote R) : (R:ℝ) ≤ ‖x‖ := by
  have ho := (mem_remote.mp hx).2
  have he := norm_le_pi_norm x 0
  rw [Int.norm_eq_abs] at he
  refine le_trans ?_ he
  exact_mod_cast ((show (R:ℤ) ≤ x 0 by omega).trans (le_abs_self _))

theorem reflected (hα : 0 < α) (hρ : 3/2 < ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) :
    Reflected α ρ C := by
  obtain ⟨δ,K,L,hd,hK,hL,hg⟩ := Marked.Geometry.obtain_at hα hρ hρ' hC
  obtain ⟨c,hc,hs⟩ := Marked.Harmonic.lower hα hρ hρ' hC hd
  obtain ⟨Z,hZ,he⟩ := Marked.Exchange.average (show 0 ≤ ρ by linarith) hρ' hC hK
  have hC' := zero_lt_one.trans_le hC
  refine ⟨Average.reward c C δ Z L,Average.reward_pos hc hC' hd hZ hL,?_⟩
  filter_upwards [hg,hs] with i hi hi' β j h w hw
  have hij := h.separated
  obtain ⟨U,V,Y,hp⟩ := hi β j hij h.inner h.outer h.small
  have hy : Y ⊆ box (2^i) := hp.near.trans (Critical.Cut.box_subset (Nat.div_le_self _ _))
  obtain ⟨x,hx,z,hz,hh⟩ := hi' β j hij h.outer h.large Y hy hp.volY
  have hr : 8 * 2^i ≤ 2^j := by
    rw [show 8 = (2:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine Average.window (Return.Active.band β) (by positivity) (by omega)
    hc hC' hd hK hL hZ hp hx hz hh h.ratio ?_ hw
  intro u hu
  unfold Average.ExcessBound
  rw [Nat.cast_pow,Nat.cast_two]
  exact he β hr (norm_remote hx) (norm_remote hz) hp.right hp.near h.small
    (hp.upper x hx u (hp.left hu)) (hp.upper z hz u (hp.left hu))

variable {D : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {E : Set ℕ}

theorem WidePairs.square (h : WidePairs s E α ρ C) (hα : 0 < α)
    (hρ : 3/2 < ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) {c : ℝ} (hc : 0 < c)
    (hd : Axis s E c) : ∃ ε > (0:ℝ), Square s E ε :=
  h.to_square hc hd (reflected hα hρ hρ' hC)

theorem impossible_of_wide (hF : Family s F) (hE : E ⊆ middle)
    (hden : IntegerCharge.Growth.Return.Dense E) (hα : 0 < α) {H : ℝ} (hH : 0 < H)
    (hh : History s E α H) (hρ : 3/2 < ρ) (hρ' : ρ < 3)
    (hC : 1 ≤ C) (hp : WidePairs s E α ρ C)
    (hneg : ∀ U : Tail, E ∈ U.val → fourthCumulant (F U) first (fun _ => plateau) < 0) :
    False := by
  obtain ⟨c,hc,hd⟩ := hh.axis hα hH
  obtain ⟨ε,hε,hsq⟩ := hp.square hα hρ hρ' hC hc hd
  exact impossible_of_square hF hE hden hα hH hh hε hsq hneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
