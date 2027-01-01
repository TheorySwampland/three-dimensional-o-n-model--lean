module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color

/-! Reindex all color assignments of the exponential series to read the same source after a signed spin transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Recovery.Letter.Restart.Symmetry (spin)
open Meet.Restart.Tagged.Omit (internal)
open scoped Topology Classical

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}
    (ρ : Recovery.Letter.Restart.Symmetry.Spin)

def Signed (K : Kernel 2) : Prop :=
  ∀ n (ρ : Recovery.Letter.Restart.Symmetry.Spin) (c : Fin n → Fin 2) (x : Config 2 n),
    K n c x = (∏ i, ρ.sign (c i)) * K n (ρ.perm ∘ c) x

theorem permuted_entry (f : SpinTest 2) (x : Point 2) (i : Fin (2 : ℕ+)) :
    internal ρ f x (ρ.perm i) = ρ.sign i * f x i := by
  have hv (j : Fin (2 : ℕ+)) (q : Critical.RealTest) :
      internal ρ (Critical.componentTest (N := 2) j q) =
        ρ.sign j • Critical.componentTest (N := 2) (ρ.perm j) q := by
    apply SchwartzMap.ext
    intro y
    exact Recovery.Letter.Restart.Symmetry.spin_component ρ j q y
  change Critical.projectTest (N := 2) (ρ.perm i) (internal ρ f) x = _
  conv_lhs => rw [← Critical.sum_component_project f,map_sum,map_sum,_root_.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [hv,map_smul]
    erw [Critical.project_component,ite_eq_left rfl]
    rfl
  · intro j _ hj
    rw [hv,map_smul]
    erw [Critical.project_component,ite_eq_right (ρ.perm.injective.ne hj.symm),smul_zero]
    rfl
  exact fun h => (h (Finset.mem_univ i)).elim

theorem Signed.diagonal_eq (h : Signed K) (f : SpinTest 2) (n : ℕ) :
    diagonal K f n = diagonal K (internal ρ f) n := by
  let e : Equiv.Perm (Fin n → Fin 2) :=
    ⟨fun c => ρ.perm ∘ c,fun c => ρ.perm.symm ∘ c,
      fun c => by funext i; simp,fun c => by funext i; simp⟩
  refine Fintype.sum_equiv e _ _ fun c => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hprod : (∏ i, internal ρ f (x i) (e c i)) =
      (∏ i, ρ.sign (c i)) * ∏ i, f (x i) (c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => permuted_entry ρ f (x i) (c i)
  exact (congrArg (· * ∏ i, f (x i) (c i)) (h n ρ c x)).trans
    ((mul_assoc _ _ _).trans ((mul_left_comm _ _ _).trans
      (congrArg (K n (ρ.perm ∘ c) x * ·) hprod.symm)))

theorem Signed.invariant (h : Signed K) (f : SpinTest 2) :
    generate K (internal ρ f) = generate K f :=
  tsum_congr fun n => congrArg ((n.factorial:ℝ)⁻¹ * ·) (h.diagonal_eq ρ f n).symm

theorem Signed.law (h : Signed K) (hg : Reference.Generates (Reference.line (generate K)) μ) :
    SignedLaw μ := by
  intro s
  apply Subtype.ext
  refine (hg.preserving (internal s) ?_).map_eq
  intro f
  exact Eventually.of_forall fun t => by rw [Reference.line,Reference.line,← map_smul,h.invariant]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
