module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Map
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Positivity

/-! A disk of arbitrary radius has the exterior identity in every
larger circular chart. Use one good reference disk and transport
both the disk and the chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius

open Set Metric Filter
open Loop.Time
open Cell (Dilates ExteriorExact)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {p c : ℂ} {R b : ℝ}

theorem disk (q : Lower.Source G τ V) (hd : Dilates G) (hR : 0 < R) (hb : 0 < b)
    (hi : ball c b ⊆ ball p R) :
    ExteriorExact (planeNet G.net) (ball p R) (ball c b) := by
  have hc := Dual.countable_exception (D := fun t => ball 0 t) (I := Ioi (0:ℝ)) q
    (fun _ _ => isBounded_ball) (fun _ _ => isOpen_ball) (fun _ ht => ⟨0,mem_ball_self ht⟩)
    (fun _ _ _ _ h => closure_ball_subset_closedBall.trans (closedBall_subset_ball h))
  obtain ⟨t,ht,ht₀,_⟩ := (hc.dense_compl ℝ).exists_between (zero_lt_one : (0:ℝ) < 1)
  have hu : (planeNet G.net (closure (ball 0 t))ᶜ).commutant = planeNet G.net (ball 0 t) :=
    by_contra fun h => ht ⟨ht₀,h⟩
  have hs := div_pos hb ht₀
  have he : zoom c hs ⁻¹' ball c b = ball 0 t := by
    rw [zoom_ball,div_div_cancel₀ hb.ne']
  have hp : zoom c hs ⁻¹' ball p R = ball ((b/t)⁻¹ • (p-c)) (R/(b/t)) := by
    rw [zoom_eq]
    refine Rim.chart_ball hs ?_ R
    simp only [Rim.chart,Corner.Chart.placePlane,rotation_apply,Circle.coe_one,one_mul,
      smul_inv_smul₀ hs.ne',sub_add_cancel]
  have hw : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  apply (outer (zoom_acts q hd c hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mp
  exact Cell.exterior_exact hw (isOpen_ball.preimage (zoom c hs).continuous)
    (by rw [hp]; exact Cell.disk hw _ (div_pos hR hs)) (preimage_mono hi)
    (by rw [he]; exact hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius
