module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Center

/-! The detector one step past the center has bounded homogeneous
coefficients, uniformly along the original sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference Meet Meet.Reading
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}

open Jet (Series Fields Laws Solvers factor_le maximum_pos)
open Word.Arm (Sampling)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)

variable {m N : ℕ} {K : Channel (width m) A} {κ r : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l g : Filter ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    (h : Series g R β hc hκ hq hh D hN hs u w r Y F)
    (hR : ∀ᶠ s in g, 1 ≤ R s)

include h in
omit [FiniteDimensional ℝ X] in
theorem following_graded (s n : ℕ) : Ray.graded (n+1) (fun x => F s x n (R s+1)) :=
  ((h.built s).backward n (R s+1)).law (u n)

include h hR

omit [FiniteDimensional ℝ X] in
theorem following_priced :
    Ray.priced g (fun s => q s (R s+1)) (fun s n x => F s x n (R s+1)) := by
  intro n
  obtain ⟨j,t,_,hb⟩ := (h.stage n).backward h.built
  obtain ⟨C,hC,hb⟩ := hb 1 one_pos _ (maximum_pos (u n))
  refine ⟨j,t,C*discount 1 1,(mul_pos hC (discount_pos ..)).le,?_⟩
  filter_upwards [hb,hR] with s hb hs x hx
  have h₀ := hb x (factor_le _ _ hx) (R s+1) (by omega)
  rwa [show ((R s+1:ℕ):ℤ) - R s = 1 by omega] at h₀

theorem following_diagonal (n : ℕ) :
    ∀ᶠ s in g, ∀ x : X, following R F s (n+1) (fun _ => x) =
      Reverse.extend (F s x n (R s+1)) := by
  filter_upwards [(following_priced h hR).unit n] with s hu x
  exact Ray.diagonal (directions X) (fun d x => F s x d (R s+1)) hu
    (following_graded h s n) x

theorem axis_diagonal (n : ℕ) :
    ∀ᶠ s in g, ∀ x : X, axis D R F s (n+1) (fun _ => x) =
      Reverse.center D hN (hs s) (F s x n (R s+1)) := by
  filter_upwards [following_diagonal h hR n] with s hd x
  change (Test.tests A).cylinders.operator D (following R F s (n+1) (fun _ => x)) = _
  rw [hd,Ray.center D hN (hs s)]

theorem axis_bound (d : ℕ) :
    ∃ C : ℝ, ∀ᶠ s in g, ∀ x : X, ‖x‖ ≤ 1 → ‖axis D R F s d (fun _ => x)‖ ≤ C := by
  cases d with
  | zero =>
    refine ⟨0,Eventually.of_forall fun s x _ => ?_⟩
    change ‖(Test.tests A).cylinders.operator D (following R F s 0 (fun _ => x))‖ ≤ 0
    rw [following,Row.zero,_root_.zero_apply,map_zero,norm_zero]
  | succ d =>
    obtain ⟨k,a,C,hC,hv⟩ := following_priced h hR d
    refine ⟨C*(1+N)^a*Sensor.weight D hN,?_⟩
    filter_upwards [hv,axis_diagonal h hR d] with s hv hd x hx
    rw [hd]
    exact Reverse.center_bound D hN (hs s) hC (hv x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
