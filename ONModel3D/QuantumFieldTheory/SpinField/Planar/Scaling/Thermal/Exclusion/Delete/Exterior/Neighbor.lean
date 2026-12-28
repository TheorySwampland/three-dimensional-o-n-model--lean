module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Dual

/-! The fine disk is measured one heat step later than the coarse disk on
their common reflection plane. The two diagonal limits follow from the
individual board readings, leaving just the mixed inner product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Board radius size scale_limit read rescale offset offset_norm)
open Detection.Mixing (Resolution multiplier Pairing distance distance_le reflection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
    {a M : ℝ} {x : Resolution P} {D : P.E →L[ℝ] P.E}

theorem half_multiplier (d : ℝ) :
    multiplier 3 d = (2:ℝ)^d * multiplier 4 d := by
  rw [multiplier,multiplier,show (4:ℕ) = 1+3 by decide,pow_add,pow_one,
    Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul]

theorem neighbor (hd : 0 ≤ P.bottom χ) (hx : P.project χ (x.state 0) = x.state 0)
    (hm : ‖x.state 0‖ ≤ M) (hD : ‖D‖ ≤ 1)
    {F G : ι → Wall.Observable}
    (h : ∀ k, Pairing P l F G (fun i => distance (radius a (N i)) k)
      (D (x.state (k+4))) (D (x.state (k+3)))) :
    Matches P χ l N F G a M := by
  let v := x.component hx
  refine ⟨offset v 4,offset v 3,(offset_norm v hd _).trans hm,
    (offset_norm v hd _).trans hm,?_,fun k => ⟨D,hD,h k⟩⟩
  change multiplier 3 (P.bottom χ) • v.mode (P.bottom χ) =
    (2:ℝ)^(P.bottom χ) • multiplier 4 (P.bottom χ) • v.mode (P.bottom χ)
  rw [smul_smul,half_multiplier]

theorem half_scale (hn : Tendsto N l atTop) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun i => (distance (radius a (N i)) k : ℝ) / N i)
      l (𝓝 ((2:ℝ)^(k+1+3) * (a/2))) := by
  rw [show k+1+3 = k+3+1 by omega,pow_succ,show (2:ℝ)^(k+3) * 2 * (a/2) =
    2^(k+3)*a by ring]
  exact scale_limit hn ha k

theorem distance_pos (hn : Tendsto N l atTop) (ha : 0 < a) (k : ℕ) :
    ∀ᶠ i in l, 1 ≤ distance (radius a (N i)) k := by
  filter_upwards [(Detection.Positive.radius_large ha hn).eventually_ge_atTop 1] with i hi
  exact (show 1 ≤ 2 * radius a (N i) by omega).trans (distance_le _ _)

theorem fitted_neighbor {b : Board l N (a / 2)} {c : Board l N a}
    {F : b.Action} {G : c.Action} {K : Board.Patch N (a/2)} {J : Board.Patch N a}
    {T : ∀ i, Detection.Positive.Square.Map (size (a/2) (N i))}
    {U : ∀ i, Detection.Positive.Square.Map (size a (N i))}
    (hn : Tendsto N l atTop) (ha : 0 < a)
    (hb : b.Fitted K T F) (hc : c.Fitted J U G)
    (hf : b.Resolves F x D) (hg : c.Resolves G x D)
    (hcross : ∀ k : ℕ, Tendsto (fun i => reflection (read _ (K i)) (read _ (J i))
      (distance (radius a (N i)) k)) l (𝓝 ⟪D (x.state (k+4)),D (x.state (k+3))⟫_ℝ)) (k : ℕ) :
    Pairing P l (fun i => read _ (K i)) (fun i => read _ (J i))
      (fun i => distance (radius a (N i)) k)
      (D (x.state (k+4))) (D (x.state (k+3))) := by
  have hp := distance_pos hn ha k
  refine ⟨?_,hcross k,?_⟩
  · rw [real_inner_self_eq_norm_sq]
    exact hb.trace hp (hf.2 (k+1) _ (half_scale hn ha k))
  rw [real_inner_self_eq_norm_sq]
  exact hc.trace hp (hg.2 k _ (scale_limit hn ha k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
