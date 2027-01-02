module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Square
import Mathlib.Tactic.Positivity

/-! Choose a common exponential upper bound for all inverse normalizers on a true lattice, using the reference signal in the source certificate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Flow.Frame κ} {m g s j k : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    {p : Read.Budget k}
local notation "Y" => fun j => Entry.thin m g j
local notation "T" => fun j => Survey.panel K ((Y) j) mark
local notation "V" => Profile.sample T U
local notation "D" => Profile.test U s (-(j:ℤ))

open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Recovery.Letter.Restart.Symmetry (Group3)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A} {ν : State} {β : Group3 →* Equiv.Perm A} {a₀ a₁ μ : ℝ}

def History (K : Channel (width m) A) (g : ℕ) (F : Flow.Frame κ)
    (b : Book κ) (ε C : ℝ) : Prop :=
  ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
    ∀ w, Ready ε t j w → Expense.Record K g j (marks b t j w)

def Normal (K : Channel (width m) A) (g j : ℕ) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (U : ℤ → Expansion ℕ A X) (s : ℕ)
    (x : X) (k : ℕ) (r M : ℝ) : Prop :=
  ∀ i : Index w,
    let y := w.get i
    let u := Leaf.normalizer K (Entry.thin m g j) mark U s (-(j:ℤ)) x y
    0 < Profile.base ((Profile.test U s (-(j:ℤ))) (Leaf.pair K (Entry.thin m g j) mark y)) ∧
      testNorm k r u ≤ 2*coeff 0 u ∧ testNorm k r u ≤ exp (M*j)

set_option maxHeartbeats 1600000 in
theorem upper (hr : History K g F b ε C)
    (ha : Growth ν a₀ a₁) (hμ : 0 ≤ μ)
    (hsrc : Contact.Sources ν K g mark β q l F b P N ε C₀ μ)
    (hv : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hex : Contact.Expenses K Y mark q U l F b P N ε C₀) (hc : C₀ ≤ C) :
    ∃ M > (0:ℝ), ∀ α > (0:ℝ), ∀ k : ℕ, ∃ d : ℕ, ∀ᶠ s in l,
      ∀ t, F.size t ≤ P s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
      ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
        Normal K g j mark (marks b t j w) U s x k (Arm.test α k j) M := by
  obtain ⟨M,_,hm⟩ := Expense.denominator ha hμ (by norm_num : (0:ℝ) ≤ 2) hr (hsrc.later hc)
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left ..),fun α hα k => ?_⟩
  obtain ⟨E,hE,hh⟩ := hex (k+1) _ (Leaf.rootRate_pos k hα)
  obtain ⟨d,hd⟩ := eventually_atTop.mp (Leaf.inverse_root k hα hE)
  refine ⟨d,?_⟩
  filter_upwards [hm,hh] with s hs ht t hsize j hj hj' x hx w hw i
  have hg := hs t hsize j hj w hw i
  have hp := ht t hsize j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) hc).trans (mem_Icc.mp hj).1,(mem_Icc.mp hj).2⟩) x hx w hw
  have hn := Leaf.normalizer_bound (hv s (-(j:ℤ))) (Nat.ne_of_gt (Nat.mul_pos
    ((Nat.succ_pos _).trans_le (Profile.degree_ge _)) (Nat.mul_pos (by decide) (Nat.succ_pos _))))
    hp (hd j hj') i
  let y := (marks b t j w).get i
  let a := Profile.base (Profile.test U s (-(j:ℤ)) (Leaf.pair K ((Y) j) mark y))
  have heq : a = Survey.referenceMass (K := K) (g := g) (H := thickness 4 j)
      mark (marks b t j w) (q s (-(j:ℤ))) i := by
    dsimp only [a,y]
    rw [Leaf.pair_reference K ((Y) j) mark (marks b t j w) (hv s (-(j:ℤ))) i]
    exact congrFun (he s _ _) _
  rw [← heq] at hg
  have h₀ : 0 < √a := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2).trans_le hg) (exp_pos _).le
  refine ⟨Real.sqrt_pos.mp h₀,?_,hn.trans ?_⟩
  · rw [Leaf.normalizer_zero]; exact hn
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ h₀).mpr (hg.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))) h₀.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
