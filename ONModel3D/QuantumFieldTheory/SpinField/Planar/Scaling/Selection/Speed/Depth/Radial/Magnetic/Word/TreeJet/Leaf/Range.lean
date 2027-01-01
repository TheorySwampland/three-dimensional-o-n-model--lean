module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Cost

/-! All normalized references on the active words have the same factor-two upper bound relative to their physical inverse square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Filter Finset WordJet PowerSeries Real Reference
open Meet.Mixing (mean)
open Survey (allowance)
open Profile (base)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {a j k s : ℕ} {B L ε c C : ℝ}
    {R : ℕ → F.Tone → ℝ}
    {K : Channel a A} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {q : ℕ → ℤ → Letters A}
    {U : ℤ → Expansion ℕ A X}
    {r : Realization b t}

local notation "T" => fun j => Survey.panel K (Y j) m
local notation "G" => Profile.sample T U
local notation "Q" => q s (-(j:ℤ))




open TreeJet.Leaf (normalizer pair rootRate)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {m₀ : ℕ} {K₀ : Channel (width m₀) A}
    [MeasurableSingletonClass A] {α : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem Expenses.normalizers (h : Expenses K₀ Y m q U l F b P N ε C)
    (hc : ∀ s n, TreeJet.Consistent U s n) (k : ℕ) (ha : 0 < α) :
    ∃ D ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s),
      ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
      ∀ i : Survey.Index (marks b t j w),
        let a₀ := (marks b t j w).get i
        testNorm k (Arm.test α k j) (normalizer K₀ (Y j) m U s (-(j:ℤ)) x a₀) ≤
          2*(√(base (Profile.test U s (-(j:ℤ)) (pair K₀ (Y j) m a₀))))⁻¹ := by
  obtain ⟨M,hM,hp⟩ := h (k+1) _ (TreeJet.Leaf.rootRate_pos k ha)
  obtain ⟨D,hD,hh⟩ := enlarge (F := F) (TreeJet.Leaf.inverse_root k ha hM)
    (le_max_left 1 C)
  refine ⟨D,(le_max_left ..).trans hD,?_⟩
  filter_upwards [hp] with s hs t ht j hj x hx w hw i
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hu := hs t ht j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) ((le_max_right ..).trans hD)).trans h₁,h₂⟩) x hx w hw
  refine TreeJet.Leaf.normalizer_bound (hc s (-(j:ℤ))) ?_ hu (hh t j h₁) i
  exact Nat.ne_of_gt (Nat.mul_pos ((Nat.succ_pos _).trans_le (Profile.degree_ge _))
    (Nat.mul_pos (by decide) (Nat.succ_pos _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
