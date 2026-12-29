module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Patch

/-! A fixed-size record on the free-state marginals gives bounded product
tests on the sampled mesh and any of its ultrafilter refinements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Loop.Time.Light
open NonGaussian (betaChi)

def fixed (A : ℕ → Finset Sweep.Site) : Patch :=
  fun i _ => A i

private theorem via_joint {a b : ℕ} {δ : ℝ} (A B P Q : Patch) (i n m : ℕ)
    (hAB : Disjoint (A i n) (B i n)) (hPQ : Disjoint (P i n) (Q i n))
    (h : Via (Fin a) (Fin b) δ
      (finiteJoint (Plane.data (Plane.sample n)) (Plane.block m (Plane.layer n))
        (Plane.block_disjoint m hAB))
      (finiteJoint (Plane.data (Plane.sample n)) (Plane.block m (Plane.layer n))
        (Plane.block_disjoint m hPQ))) :
    Via (Fin a) (Fin b) δ (A.joint B (i,n,m)) (P.joint Q (i,n,m)) := by
  let μ := Plane.data (Plane.sample n)
  let D := Plane.block m (Plane.layer n)
  let F (X Y : Finset Sweep.Site) (hX : Disjoint (A i n) X) (hY : Disjoint (P i n) Y) :=
    Via (Fin a) (Fin b) δ (finiteJoint μ D (Plane.block_disjoint m hX))
      (finiteJoint μ D (Plane.block_disjoint m hY))
  have he (X Y : Finset Sweep.Site) (hX : Disjoint (A i n) X) (hY : Disjoint (P i n) Y)
      (hx : X = B i n) (hy : Y = Q i n) : F X Y hX hY := by
    subst X
    subst Y
    exact h
  exact he (Patch.remove A B i n) (Patch.remove P Q i n)
    disjoint_sdiff_self_right disjoint_sdiff_self_right
    (Finset.sdiff_eq_self_of_disjoint hAB.symm) (Finset.sdiff_eq_self_of_disjoint hPQ.symm)

theorem lift_mesh {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hV : (V : Filter Index) ≤ mesh U) {A B P Q : ℕ → Finset Sweep.Site}
    (h : ∀ δ : ℝ, 0 < δ → ∃ a b : ℕ, ∀ᶠ i in U,
      ∃ ha : A i ⊆ P i, ∃ hb : B i ⊆ Q i, ∃ hd : Disjoint (P i) (Q i),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Plane.data ν
        let D := Plane.block m (Plane.layer n)
        Via (Fin a) (Fin b) δ (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
          (finiteJoint μ D (Plane.block_disjoint m hd))) :
    Lift (V : Filter Index) ((fixed A).joint (fixed B)) ((fixed P).joint (fixed Q)) := by
  refine lift_of_close ((fixed A).positive (fixed B)) ((fixed A).normalized (fixed B))
    ((fixed P).positive (fixed Q)) ((fixed P).normalized (fixed Q)) ?_
  intro δ hδ
  obtain ⟨a,b,he⟩ := h (δ/2) (half_pos hδ)
  refine ⟨a,b,?_⟩
  have hf : ∀ᶠ p in mesh U, Via (Fin a) (Fin b) δ
      ((fixed A).joint (fixed B) p) ((fixed P).joint (fixed Q) p) := by
    apply eventually_mesh.mpr
    filter_upwards [he] with i hi
    obtain ⟨ha,hb,hd,hi⟩ := hi
    have hf := via_sampled_of_free hν ha hb hd (half_pos hδ).le (half_pos hδ) hi
    exact hf.mono fun n hn => hn.mono fun m hm =>
      via_joint (fixed A) (fixed B) (fixed P) (fixed Q) i n m (hd.mono ha hb) hd
        (by
          unfold fixed
          exact hm.mono (add_halves δ).le)
  exact hf.filter_mono hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
