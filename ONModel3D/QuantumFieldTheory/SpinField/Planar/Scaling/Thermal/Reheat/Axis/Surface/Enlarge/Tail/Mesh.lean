module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Select
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Select

/-! A comparison with bounded record sizes along the thermal sequence
passes to any ultrafilter refining the sampled mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail

open Filter StatisticalMechanics.PhaseDiagram UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Contact.Outer (Lift)
open Equator.Contact.Outer.Channel (Via lift_of_close)
open Equator.Contact.Outer.Channel.Tail (fixed eventually_of_sequences)

variable (β : ℕ → Length.Band)

private theorem via_joint {a b : ℕ} {δ : ℝ} (A B P Q : Light.Patch) (i n m : ℕ)
    (hAB : Disjoint (A i n) (B i n)) (hPQ : Disjoint (P i n) (Q i n))
    (h : Via (Fin a) (Fin b) δ
      (finiteJoint (Equator.Plane.data (Surface.sample (β i) n)) (Equator.Plane.block m (Equator.Plane.layer n))
        (Equator.Plane.block_disjoint m hAB))
      (finiteJoint (Equator.Plane.data (Surface.sample (β i) n)) (Equator.Plane.block m (Equator.Plane.layer n))
        (Equator.Plane.block_disjoint m hPQ))) :
    Via (Fin a) (Fin b) δ (Surface.Patch.joint β A B (i,n,m)) (Surface.Patch.joint β P Q (i,n,m)) := by
  let μ := Equator.Plane.data (Surface.sample (β i) n)
  let D := Equator.Plane.block m (Equator.Plane.layer n)
  let F (X Y : Finset Sweep.Site) (hX : Disjoint (A i n) X) (hY : Disjoint (P i n) Y) :=
    Via (Fin a) (Fin b) δ (finiteJoint μ D (Equator.Plane.block_disjoint m hX))
      (finiteJoint μ D (Equator.Plane.block_disjoint m hY))
  have he (X Y : Finset Sweep.Site) (hX : Disjoint (A i n) X) (hY : Disjoint (P i n) Y)
      (hx : X = B i n) (hy : Y = Q i n) : F X Y hX hY := by
    subst X
    subst Y
    exact h
  exact he (Light.Patch.remove A B i n) (Light.Patch.remove P Q i n)
    disjoint_sdiff_self_right disjoint_sdiff_self_right
    (Finset.sdiff_eq_self_of_disjoint hAB.symm) (Finset.sdiff_eq_self_of_disjoint hPQ.symm)

theorem lift_mesh {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hV : (V : Filter Index) ≤ mesh U) {A B P Q : ℕ → Finset Sweep.Site}
    (h : ∀ δ : ℝ, 0 < δ → ∃ a b : ℕ, ∀ᶠ i in U,
      ∃ ha : A i ⊆ P i, ∃ hb : B i ⊆ Q i, ∃ hd : Disjoint (P i) (Q i),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Equator.Plane.data (XY.freeState (β i))
        let D := Equator.Plane.block m (Equator.Plane.layer n)
        Via (Fin a) (Fin b) δ (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
          (finiteJoint μ D (Equator.Plane.block_disjoint m hd))) :
    Lift (V : Filter Index) (Surface.Patch.joint β (fixed A) (fixed B)) (Surface.Patch.joint β (fixed P) (fixed Q)) := by
  refine lift_of_close (Surface.Patch.positive β (fixed A) (fixed B)) (Surface.Patch.normalized β (fixed A) (fixed B))
    (Surface.Patch.positive β (fixed P) (fixed Q)) (Surface.Patch.normalized β (fixed P) (fixed Q)) ?_
  intro δ hδ
  obtain ⟨a,b,he⟩ := h (δ/2) (half_pos hδ)
  refine ⟨a,b,?_⟩
  have hf : ∀ᶠ p in mesh U, Via (Fin a) (Fin b) δ
      (Surface.Patch.joint β (fixed A) (fixed B) p) (Surface.Patch.joint β (fixed P) (fixed Q) p) := by
    apply eventually_mesh.mpr
    filter_upwards [he] with i hi
    obtain ⟨ha,hb,hd,hi⟩ := hi
    have hf := via_sampled_of_free (β i) ha hb hd (half_pos hδ).le (half_pos hδ) hi
    exact hf.mono fun n hn => hn.mono fun m hm =>
      via_joint β (fixed A) (fixed B) (fixed P) (fixed Q) i n m (hd.mono ha hb) hd
        (by
          unfold fixed
          exact hm.mono (add_halves δ).le)
  exact hf.filter_mono hV

theorem lift_select {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hV : (V : Filter Index) ≤ mesh U) {L : Filter ℕ} [L.IsCountablyGenerated]
    (hL : (U : Filter ℕ) ≤ L) {A B P Q : ℕ → Finset Sweep.Site}
    (h : ∀ s : ℕ → ℕ, Tendsto s atTop L → ∀ δ : ℝ, 0 < δ → ∃ a b : ℕ, ∃ᶠ j in atTop,
      ∃ ha : A (s j) ⊆ P (s j), ∃ hb : B (s j) ⊆ Q (s j), ∃ hd : Disjoint (P (s j)) (Q (s j)),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Equator.Plane.data (XY.freeState (β (s j)))
        let D := Equator.Plane.block m (Equator.Plane.layer n)
        Via (Fin a) (Fin b) δ (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
          (finiteJoint μ D (Equator.Plane.block_disjoint m hd))) :
    Lift (V : Filter Index) (Surface.Patch.joint β (fixed A) (fixed B)) (Surface.Patch.joint β (fixed P) (fixed Q)) := by
  refine lift_mesh β hV fun δ hδ => ?_
  let R (d : ℕ × ℕ) (i : ℕ) :=
    ∃ ha : A i ⊆ P i, ∃ hb : B i ⊆ Q i, ∃ hd : Disjoint (P i) (Q i),
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Equator.Plane.data (XY.freeState (β i))
      let D := Equator.Plane.block m (Equator.Plane.layer n)
      Via (Fin d.1) (Fin d.2) δ (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Equator.Plane.block_disjoint m hd))
  have hs : ∀ s : ℕ → ℕ, Tendsto s atTop L → ∃ d, ∃ᶠ j in atTop, R d (s j) := by
    intro s ht
    obtain ⟨a,b,hab⟩ := h s ht δ hδ
    exact ⟨(a,b),hab⟩
  obtain ⟨⟨a,b⟩,hab⟩ := eventually_of_sequences hL hs
  exact ⟨a,b,hab⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail
end
