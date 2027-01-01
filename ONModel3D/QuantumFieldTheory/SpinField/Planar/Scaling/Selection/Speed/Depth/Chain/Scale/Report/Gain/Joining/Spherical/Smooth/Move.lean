module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Shift
public import NonzeroQFT.AngularVolume

/-! Compact moment densities transfer Euclidean invariance to the norm and the reflected pairing of smeared blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply shiftProbe shiftProbe_apply)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Shear.Net (Space)
open Shear.Net.Window (raw inner_raw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable (hm : Collision.HasProducts Q) (hr : RepresentsCompactMoments Q K)
    (hk : Conformal K Δ)

include hk

theorem rigid (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.transpose * U = 1)
    (b : Point 2) {n : ℕ} (c : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    K n c (fun i => U.mulVec (x i) + b) = K n c x := by
  simpa only [one_smul,Real.one_rpow,one_mul] using (hk n c x hx).1 U b 1 hU one_pos

include hr

theorem moved {a : Block} (ha : a.compact) (t : ℝ) :
    mixedMoment Q (a.map (later t)).tests = mixedMoment Q a.tests := by
  have hc : (a.map (later t)).compact := fun i => later_compact (ha i) t
  refine (hr _ _ _ hc).2.trans (Eq.trans ?_ (hr _ _ _ ha).2.symm)
  change (∫ x : Config 2 a.n, K _ a.l x * ∏ i, later t (a.f i) (x i)) = _
  let w : Config 2 a.n := fun _ => time t
  rw [← integral_add_right_eq_self _ w]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_config a.n] with x hx
  have he : K _ a.l (x+w) = K _ a.l x := by
    change K _ a.l (fun i => x i + time t) = _
    simpa only [Matrix.one_mulVec] using rigid hk 1 (by simp) (time t) a.l hx
  change K _ a.l (x+w) * (∏ i, later t (a.f i) ((x+w) i)) = _
  rw [he]
  simp only [later,shiftProbe_apply,Pi.add_apply,w,add_sub_cancel_right]

theorem paired {a b : Block} (ha : a.compact) (hb : b.compact) (t : ℝ) :
    ⟪raw hm (a.map (later t)),raw hm (b.map (later t))⟫ = ⟪raw hm a,raw hm b⟫ := by
  rw [inner_raw,inner_raw,← Block.map_join]
  exact moved hr hk (Block.compact_join ha hb) _

theorem forward {a b : Block} (ha : a.compact) (hb : b.compact) (t s : ℝ) :
    ⟪raw hm ((a.map (later t)).map mirror),raw hm (b.map (later s))⟫ =
      ⟪raw hm (a.map mirror),raw hm (b.map (later (t+s)))⟫ := by
  have ha' : ((a.map (later t)).map mirror).compact :=
    fun i => mirror_compact (later_compact (ha i) t)
  have hb' : (b.map (later s)).compact := fun i => later_compact (hb i) s
  rw [← paired hm hr hk ha' hb' t]
  simp only [Block.map,← Function.comp_assoc,later_reflect,later_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
