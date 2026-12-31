module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Balance of a central charge with the two end readings and the two lateral terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

variable {s q D d b₀ b₁ M N : ℝ} {T : Point 2 → Tensor} {V : Point 2 → Point 2}

private theorem bottom_face (hq : 0 < q) (hd : 0 < d) (h : Regular q d (below T V s))
    (hb : EdgeBound q d (below T V s) M) :
    (∫ τ in Ioc 0 (9*d/8), ∫ z, density T V (χ s q d) (point (s-τ) z)) =
      side q d (below T V s) + cap q d (below T V s) := by
  rw [side,cap,← integral_add (h.side_integrable hq hd hb) (h.cap_integrable hq hd)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ ht => ?_
  simp_rw [density_below hd ht.1]
  rw [← integral_smul,← integral_smul]
  exact integral_add ((h.edge_slice hq ht).smul (height d τ)) ((h.cap_slice hq ht).smul (pulse d τ))

private theorem top_face (hq : 0 < q) (hd : 0 < d) (h : Regular q d (above T V s))
    (hb : EdgeBound q d (above T V s) M) :
    (∫ τ in Ioc 0 (9*d/8), ∫ z, density T V (χ s q d) (point (s+τ) z)) =
      side q d (above T V s) - cap q d (above T V s) := by
  rw [side,cap,← integral_sub (h.side_integrable hq hd hb) (h.cap_integrable hq hd)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ ht => ?_
  simp_rw [density_above hd ht.1]
  rw [← integral_smul,← integral_smul]
  exact integral_sub ((h.edge_slice hq ht).smul (height d τ)) ((h.cap_slice hq ht).smul (pulse d τ))

theorem charge_eq (hq : 0 < q) (hd : 0 < d)
    (hi : Integrable (density T V (χ s q d)))
    (hl : Regular q d (below T V s)) (hu : Regular q d (above T V s))
    (hm : EdgeBound q d (below T V s) M) (hn : EdgeBound q d (above T V s) N) :
    charge T V (χ s q d) = cap q d (below T V s) - cap q d (above T V s) +
      side q d (below T V s) + side q d (above T V s) := by
  rw [charge,halves s (by positivity : 0 < 9*d/8) hi (fun _ z ht => density_zero hd ht z),
    bottom_face hq hd hl hm,top_face hq hd hu hn]
  ring

theorem decompose (hD : 0 < D) (hs : 64*D < s) (hq : s ≤ q)
    (h₀D : b₀ < D) (h₁s : b₁ < s/100) (hV : Continuous V)
    (hlim : Tendsto (fun L => charge T V (enlarge L)) atTop (𝓝 0))
    (ho : Flat T V (outside s b₀ b₁))
    (hu : ∀ d, 0 < d → d ≤ s/50 → Flat T V (upper s d))
    (hl : ∀ d, 0 < d → d ≤ s/50 → Flat T V (lower s d)) (n : ℕ) :
    let d := depth s n
    charge T V (enlarge D) + (cap q d (below T V s) - cap q d (above T V s) +
      side q d (below T V s) + side q d (above T V s)) = 0 := by
  have hs' : 0 < s := by linarith
  have hd := depth_pos hs' n
  have hd' := depth_le hs' n
  obtain ⟨hi,he⟩ := balance_data hD hs hq h₀D h₁s hV hlim ho hu hl n
  have hb := fun {f : ℝ → ℝ} (hf : Continuous f) =>
    edge_bound hf hq (by linarith : b₀ < 2*s) (by linarith : b₁ < 2*s) hV ho (depth s n)
  obtain ⟨M,hm⟩ := hb (f := fun t => s-t) (continuous_const.sub continuous_id)
  obtain ⟨N,hn⟩ := hb (f := fun t => s+t) (continuous_const.add continuous_id)
  rw [charge_eq (hs'.trans_le hq) hd hi (regular_below q hd hd' hV hl)
    (regular_above q hd hd' hV hu) hm hn] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
