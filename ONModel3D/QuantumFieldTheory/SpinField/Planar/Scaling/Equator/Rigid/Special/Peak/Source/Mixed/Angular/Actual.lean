module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A narrow wedge of the physical two-scalar table is an ordinary
matrix element between the plane vector and a transverse translate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Peak.Wall.Width (Reading output)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Insertion (axisSite)
open Displacement (step)
open WallFilter.Shift (Sliding tangent)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {k : Fin 3} {a b : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H}
    {M : Translation H} {x : H}

def pair (k : Fin 3) (a b : ℝ) : Config 2 2 := ![0, Pi.single 2 a + Pi.single k b]

theorem pair_injective (hk : k ≠ 2) (ha : 0 < a) (b : ℝ) :
    Function.Injective (pair k a b) := by
  have hv : (Pi.single 2 a + Pi.single k b : Point 2) ≠ 0 := by
    intro he
    have hu := congrFun he 2
    simp [Pi.single_eq_of_ne hk.symm,ha.ne'] at hu
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [pair,hv.symm]

private theorem shift_limit {m : ℕ → ℕ} (ht : Tendsto t u atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/terminal (t i)) u (𝓝 b)) (k : Fin 3) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) (m i • step k)) u
      (𝓝 (Pi.single k b : Point 2)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = k
  · subst j
    rw [Pi.single_eq_same]
    refine hm.congr' ?_
    filter_upwards [(tendsto_terminal.comp ht).eventually_gt_atTop 0] with i hi
    change 0 < terminal (t i) at hi
    simp [Stress.position,step,mesh_val hi,div_eq_mul_inv,mul_comm]
  simp [Stress.position,step,Pi.single_eq_of_ne hj]

private theorem pair_limit {w : ℕ → Site} {q : ℕ → ℕ} (ht : Tendsto t u atTop)
    (hq : Tendsto (fun i => (q i:ℝ)/terminal (t i)) u (𝓝 (a/2)))
    (hw : Tendsto (fun i => Stress.position (mesh (terminal (t i))) (w i)) u
      (𝓝 (Pi.single k b : Point 2))) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ ![0,axisSite (q i)+w i])
      u (𝓝 (pair k a b)) := by
  have hv : Tendsto (fun i => Stress.position (mesh (terminal (t i))) (axisSite (q i)))
      u (𝓝 (Pi.single 2 a : Point 2)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases hj : j = 2
    · subst j
      rw [Pi.single_eq_same]
      have hl := hq.const_mul 2
      rw [mul_div_cancel₀ _ two_ne_zero] at hl
      refine hl.congr' ?_
      filter_upwards [(tendsto_terminal.comp ht).eventually_gt_atTop 0] with i hi
      change 0 < terminal (t i) at hi
      simp only [Stress.position,axisSite,mesh_val hi,Pi.single_eq_same,Int.cast_mul,Int.cast_ofNat,
        Int.cast_natCast,div_eq_mul_inv]
      ring
    simp [Stress.position,axisSite,Pi.single_eq_of_ne hj]
  refine tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · change Tendsto (fun i => Stress.position (mesh (terminal (t i))) 0) u (𝓝 (0:Point 2))
    exact tendsto_const_nhds.congr fun _ => by funext; simp [Stress.position]
  refine (hv.add hw).congr fun i => ?_
  funext l
  simp [Stress.position,mul_add]

theorem actual (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hc : Current.BoundedTwist) (hx : Scalar u t X) (A : Table u ν t X)
    (hs : Sliding C (terminal ∘ t) j M) (hk : k ≠ 2) (ha : 0 < a)
    (hr : Reading C (terminal ∘ t) j X (a/2) x) (hb : 0 < b) (hd : b < a/2/512) :
    A.H 2 ![none,none] (pair k a b) = (⟪x,M.op (b • plane (tangent k)) x⟫_ℂ).re := by
  obtain ⟨m,hm,hread⟩ := hs.read hk hb hx.bounded hr
  have hn := tendsto_terminal.comp ht
  have hq := radius_limit hn (half_pos ha)
  have hw := shift_limit ht hm k
  have hv := (A.read ![none,none]).moving (pair_injective hk ha b) (pair_limit ht hq hw)
  have hd' : ‖(Pi.single k b : Point 2)‖ < a/2/512 := by
    simpa [Pi.norm_single,abs_of_pos hb] using hd
  obtain ⟨_,_,hy⟩ := shift_price hc hn hx.price hw hd'
  have hδ : 0 < a/2/512 := by positivity
  obtain ⟨_,_,h⟩ := hx.price
  refine tendsto_nhds_unique hv ((reading_pair hr hread hq).congr' ?_)
  filter_upwards [hx.symmetry,hy,h _ hδ,(time_order hn (radius_limit hn hδ) hq (by linarith)).1,
    (time_order hn (shift_radius hn hδ) hq (by linarith)).1] with i hi hj hl hu hv'
  rw [← mirror_pair hν hl.1 hj.1 (dependsOn_box_mono hu.le hl.2.1)
    (dependsOn_box_mono hv'.le hj.2.1) hi (by simp [step,hk.symm])]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h₀ : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ :=
    funext fun _ => by simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp only [QFTInfra.LatticeMaximalCorrelation.shift, Fin.prod_univ_two, slots,
    Matrix.cons_val_zero, Matrix.cons_val_one, slot, h₀, Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
