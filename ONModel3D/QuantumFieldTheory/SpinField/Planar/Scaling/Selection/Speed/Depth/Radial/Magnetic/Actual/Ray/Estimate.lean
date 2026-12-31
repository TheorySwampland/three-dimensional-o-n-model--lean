module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Expansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the required uncorrected estimates from clipped finite
predictor errors on moving panels. The predictor depends only on the
base time. The clipping moment may depend on the comparison order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray

open Filter Finset Asymptotics Reference Meet Meet.Reading Meet.Clipping Meet.Trajectory
open Chain.Scale.Report (gap)
open Word.Arm (Sampling)

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}
    {b m : ℕ} {K : Channel b A} {q : Letters A} {κ : ℝ} {D : Detector A X}
    {p z : ℕ → ℤ → Letters A} {w J : ℕ → ℝ}
    (h : Linked l w m K q κ D p z)

def clipped (p q : Letters A) (hq : ∀ U x, 0 < entries q U x) (s : ℕ) :=
  Reverse.panelAt s (Test.control hq p (fun _ => 0)).correction

def Fits (G : ∀ j, ℕ → X → Reverse.Row A (S j)) : Prop :=
  ∀ i : Position l (size D p z w m), ∀ N : ℕ, ∃ k ≥ N, ∃ u a : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l,
    let j := move (i.val s) s
    let Q := z s (i.val s)
    let P := p s (i.val s)
    let r := size D p z w m s ^ N
    4/(1+(S j:ℝ)) ≤ r ∧
    Reverse.Cost Q u a (C*r)
      (clipped P Q (positive (h.source.floor _ _) h.lower) (S j) -
        ∑ n ∈ range k, G j n (D.read P-D.read Q))

omit [Nonempty A] in
theorem shift (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (h : Linked l w m K q κ D p z) (i : Position l (size D p z w m)) :
    Tendsto (fun s => move (i.val s) s) l g := by
  refine (Row.index_limit hw hJ hl i.val).congr' ?_
  filter_upwards [(Row.interior hw hJ hl h.positive h.length).inside h.positive i] with s hs
  exact ite_eq_left hs

theorem Fits.estimates (u : ∀ k, Sampling X (k+1))
    (hr : priced g (fun j => z j 0) G)
    (hg : ∀ k, ∀ᶠ j in g, graded (k+1) (G j k))
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g) (hf : Fits h G) :
    Row.Estimates l (size D p z w m) (fun j => row u (G j)) (gap D p z) h.change := by
  intro i N
  let a := size D p z w m
  let t := 2*(N+1)
  let Q := Test.samples h.lower h.source.floor
  obtain ⟨d,hrep⟩ := h.reports Q
  obtain ⟨e,he,hm⟩ := hrep.position h.positive i (show 2 ≤ t by unfold t; omega)
  have hb : (fun s => 4*3^t*e s^t) =O[l] fun s => a s^N := by
    refine Taylor.arbitrary (C := 4*3^t) (k := t) h.positive (by unfold t; omega) he
      (Meet.Green.slow_of_bound h.positive (isBigO_refl (fun _ => (1:ℝ)) l)) ?_
    filter_upwards [hm] with s hs
    rw [one_mul]
    exact ⟨by have := hs.1; positivity,le_rfl⟩
  obtain ⟨B,hB,hb⟩ := hb.exists_pos
  obtain ⟨k,hk,j,c,C,hC,hf⟩ := hf i N
  refine ⟨k,hk,max c (d t*t)+1,1+C+B,by positivity,?_⟩
  have hu := (shift hw hJ hl h i).eventually
    ((eventually_all_finset (range k)).mpr fun n _ => (hr.unit n).and (hg n))
  filter_upwards [hm,hb.bound,hf,hu,h.positive.pos] with s hs hbs hfs hus has
  let n := i.val s
  let j' := move n s
  let P := p s n
  let Z := z s n
  have hP := positive (h.target.floor s n) h.lower
  have hZ := positive (h.source.floor s n) h.lower
  have hr₀ : 0 ≤ a s ^ N := pow_nonneg has.le _
  have hd := Reverse.clipped_remainder hP hZ (H := Test.control hZ P (fun _ => 0))
    (a := d t) (k := t) hs.1 (mul_nonneg hC hr₀) hs.2 hfs.2
  rw [Real.norm_of_nonneg (by have := hs.1; positivity),Real.norm_of_nonneg hr₀] at hbs
  rw [jet,polynomial u _ k (fun r h' => hus r (mem_range.mpr h'))]
  intro r
  refine (hd r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hfs.1 le_rfl) hbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray
end
