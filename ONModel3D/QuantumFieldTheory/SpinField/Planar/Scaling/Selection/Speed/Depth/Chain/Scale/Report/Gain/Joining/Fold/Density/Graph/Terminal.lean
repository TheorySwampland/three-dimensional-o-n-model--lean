module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Site

/-! Lift the logarithmic physical sum to the derivative of the actual terminal magnetic graph, retaining the same box for all required orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}
open Critical Reference
open Meet (window depth PositiveScale)
open Meet.Weight (Room)
open Density.Transfer (extent)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x y : X}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {T : ℕ → List Signal.Mark → Profile.Panel A}
    {b₀ D n : ℕ} {C₀ C₁ : ℝ}
local notation "p₀" => Profile.sample T U
local notation "p₁" => Contact.probe b p₀
local notation "G" => Short.read b.unit b.base b.left b.right p₀
variable {a : Arm.Rate}

def Terminal (l : Filter ℕ) (w : ℕ → ℝ) (N : ℕ → ℕ)
    (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (T : ℕ → List Signal.Mark → Profile.Panel A)
    (F : Flow.Frame κ) (b : Book κ) (b₀ : ℕ) :=
  ∀ k B M : ℕ, ∃ L : ℕ, ∀ᶠ D in atTop, ∀ᶠ s in l,
    let j := depth w D s
    ∃ n : ℕ, extent b₀ j ≤ n ∧ n ≤ extent L j ∧
      ∀ t, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ i ≤ k,
      |fderiv ℝ (fun z => coeff (i+1)
          (Short.read b.unit b.base b.left b.right (Profile.sample T U) s (N s) t z)) x y -
          ∑ c ∈ box n, coeff i (site U V T b s j t x y c)| ≤ w s^M

set_option maxHeartbeats 1500000 in
theorem Deposited.terminal (h : Deposited l w U V T F b b₀)
    (hw : PositiveScale l w) (hr : Room l w P N)
    (hs : Arm.Stage l F P N G R a C₀ H) : Terminal l w N U V T F b b₀ := by
  intro k B M
  obtain ⟨L,hL⟩ := h k B 1
  refine ⟨L,?_⟩
  filter_upwards [hL,discount hw zero_lt_one zero_le_one 0 B M,
    (eventually_all_finset (range (k+1))).mpr (fun i _ => refinement hw hr hs i B M)]
    with D hd he hf
  filter_upwards [hd,he,(eventually_all_finset (range (k+1))).mpr hf]
    with s hsum hprice hdiff
  obtain ⟨n,hn,hn',hh⟩ := hsum
  refine ⟨n,hn,hn',fun t ht x y hx hy i hi => ?_⟩
  have h₁ := hdiff i (mem_range_succ_iff.mpr hi) t ht x y hx hy
  have h₂ := hh t ht x y hx hy i hi
  have hu := hprice _ (F.size_nonneg t) ht
  rw [zero_mul,Real.exp_zero,one_mul,one_mul] at hu
  rw [Nat.cast_one] at h₂
  have h₃ := (abs_add_le _ _).trans (add_le_add h₁ (h₂.trans hu))
  rw [sub_add_sub_cancel,add_halves] at h₃
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
