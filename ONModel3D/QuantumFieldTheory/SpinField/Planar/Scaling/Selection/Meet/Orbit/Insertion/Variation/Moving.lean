module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Restrict

/-! A moving insertion that lies in the belt is compared in both
volumes by the later shells. Off the belt the earlier shells remove
the connected reading, even when the point enters the larger box
for the first time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (shiftMap)

variable [DecidableEq ι] {f g : ℕ → regular hk}

def allowed (s : Stage ι hk) (x : ℕ → Site) (n : ℕ) :=
  x n ∈ box (combine (s.level n) r)

def onBelt (r j : ℕ) (x : ℕ → Site) (n : ℕ) := x n ∈ belt r j n

def short (hk : K.push q = q) (hh : Homogeneous q) (x : ℕ → Site) (v : regular hk)
    (j n : ℕ) := shiftMap hk hh (x n) (center hk (slots j) v n)

omit [DecidableEq ι] in
theorem short_close (hk : K.push q = q) (hh : Homogeneous q) (x : ℕ → Site)
    (v : regular hk) (j : ℕ) :
    Close (short hk hh x v j) (moved hk hh x v) := by
  obtain ⟨D,hD⟩ := Geometry.positive (slots j)
  exact moved_close hk hh x v (.of_forall hD)

theorem trimmed (s t : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (x : ℕ → Site) (f v : regular hk) (d : ι →₀ ℕ) :
    let W := (∅ : Finset (Fin (slots d.degree+1)))
    let F := center hk (slots d.degree) f
    let G := short hk hh x v d.degree
    Close (restrict (allowed s x) (bracket (cut s e h₀ W) s.window F G d))
      (restrict (allowed t x) (bracket (cut t e h₀ W) t.window F G d)) := by
  intro W F G
  let P := onBelt r d.degree x
  have hp (u : Stage ι hk) (n : ℕ) : P n → allowed u x n :=
    fun hn => belt_subset r d.degree (u.range n).1 hn
  have hf : Moderate F := (center_close hk _ _).moderate (Moderate.const _)
  have hg : Moderate G := (short_close hk hh x v _).moderate (moved_moderate hk hh x v)
  have hi (i) (hi : i ∈ late d.degree) : Inside (innerBox r i) (restrict P G) := by
    refine .of_forall fun n => ?_
    unfold restrict
    split
    · rename_i h₁
      exact (moved_supported hk hh (x n) _ v).mono (near hi h₁)
    exact Supported.zero _ _
  have ha (u : Stage ι hk) (i) (hi : i ∈ early d.degree) :
      Away i (restrict (fun n => ¬ P n ∧ allowed u x n) G) := by
    refine .of_forall fun n => ?_
    unfold restrict
    split
    · rename_i h₁
      obtain ⟨N,hN⟩ := far hi (show x n ∉ belt r d.degree n from h₁.1)
      exact ⟨N,(moved_supported hk hh (x n) _ v).mono hN⟩
    exact ⟨0,Supported.zero _ _⟩
  have hu (u : Stage ι hk) := outside u he hh h₀ (d := d) (early_card d.degree)
    (fun _ => early_ok) hf (fun i _ => center_inside hk i f) (restrict_moderate _ hg) (ha u)
  rw [restrict_bracket _ _ P _ (hp s),restrict_bracket _ _ P _ (hp t)]
  exact (both_inside s t he hh h₀ (d := d) (late_card d.degree)
    (fun _ => late_ok) hf (fun i _ => center_inside hk i f) (restrict_moderate _ hg) hi).add
      ((hu s).sub (hu t))

theorem moving (s t : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (x : ℕ → Site) (f v : regular hk) (d : ι →₀ ℕ) :
    let B (u : Stage ι hk) := restrict (allowed u x)
      (bracket (exponential e (u.full h) (u.full_zero h₀)) u.window
        (fun _ => f) (moved hk hh x v) d)
    Close (B s) (B t) := by
  intro B
  have ht (u : Stage ι hk) := restrict_close (allowed u x) (trim u hh e h₀ (slots d.degree)
    (Moderate.const f) (moved_moderate hk hh x v) (center_close hk (slots d.degree) f).symm
    (short_close hk hh x v d.degree).symm d)
  exact (ht s).trans ((trimmed s t he hh h₀ x f v d).trans (ht t).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
