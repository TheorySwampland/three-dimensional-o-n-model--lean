module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Piece

/-! Each coefficient of an exterior perturbation may have its own
outer support. Only the omitted inner box matters for the comparison.
Closure under the exponential is taken before the normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset Site}
    {i : Fin (k+1)} {f g : ℕ → regular hk} {u v w : Potential ι hk}

private theorem enlarge {U : Finset Site} {l m : ℕ} {x : regular hk}
    (h : Supported (box l \ U) x) (hm : l ≤ m) : Supported (box m \ U) x :=
  h.mono (sdiff_subset_sdiff (Critical.Cut.box_subset hm) (Subset.refl _))

theorem Away.add (hf : Away i f) (hg : Away i g) : Away i (f+g) := by
  filter_upwards [hf,hg] with n hn hn'
  obtain ⟨a,h₁⟩ := hn
  obtain ⟨b,h₂⟩ := hn'
  exact ⟨max a b,(enlarge h₁ (le_max_left _ _)).add (enlarge h₂ (le_max_right _ _))⟩

theorem Away.times (hf : Away i f) (hg : Away i g) : Away i (productSeq f g) := by
  filter_upwards [hf,hg] with n hn hn'
  obtain ⟨a,h₁⟩ := hn
  obtain ⟨b,h₂⟩ := hn'
  exact ⟨max a b,(enlarge h₁ (le_max_left _ _)).times (enlarge h₂ (le_max_right _ _))⟩

theorem Away.smul (hf : Away i f) (c : ℝ) : Away i (c • f) := by
  filter_upwards [hf] with n hn
  exact ⟨hn.choose,hn.choose_spec.smul c⟩

theorem Away.zero (i : Fin (k+1)) (hk : K.push q = q) : Away i (0 : ℕ → regular hk) :=
  .of_forall fun _ => ⟨0,Supported.zero hk _⟩

theorem away_weight (e : Estimates hk) (h₀ : ∀ n, u n 0 = 0)
    (h : ∀ d, Away i (fun n => u n d)) : RowAway (exponential e u h₀) i :=
  boltzmann_induction e u h₀ (fun _ => Away i)
    (.of_forall fun _ => ⟨0,Supported.one e _⟩) (fun _ => Away.zero i hk)
    (fun _ _ _ => Away.add) (fun _ _ _ _ => Away.times)
    (fun _ c _ hf => hf.smul c) h

theorem inner_weight (e : Estimates hk) (h₀ : ∀ n, u n 0 = 0)
    (h : ∀ n d, Supported (innerBox r i n) (u n d)) :
    RowSupport (exponential e u h₀) (innerBox r i) :=
  fun d => .of_forall fun n => supported_boltzmann e (h₀ n) (h n) d

theorem split_weight (e : Estimates hk)
    (h₀ : ∀ n, u n 0 = 0) (hv₀ : ∀ n, v n 0 = 0) (hw₀ : ∀ n, w n 0 = 0)
    (h : ∀ n, u n = v n + w n) :
    Factors (exponential e u h₀) (exponential e v hv₀) (exponential e w hw₀) := by
  have he : u = v + w := funext h
  subst u
  intro n
  exact funext (entry_add e (v n) (w n) (hv₀ n) (hw₀ n))

theorem Screen.separate (he : Screen e) (hv : Fits i S)
    (h₀ : ∀ n, u n 0 = 0) (hv₀ : ∀ n, v n 0 = 0) (hw₀ : ∀ n, w n 0 = 0)
    (h : ∀ n, u n = v n + w n)
    (h₁ : ∀ d, Moderate (fun n => v n d)) (h₂ : ∀ d, Moderate (fun n => w n d))
    (hi : ∀ n d, Supported (innerBox r i n) (w n d))
    (ho : ∀ d, Away i (fun n => v n d))
    (hf : Moderate f) (hf' : Inside (innerBox r i) f) (d : ι →₀ ℕ) :
    Close (response (exponential e u h₀) S f d)
      (response (exponential e w hw₀) (middleBox i) f d) :=
  he.divide hv (split_weight e h₀ hv₀ hw₀ h) (moderate_entry e hv₀ h₁)
    (moderate_entry e hw₀ h₂) (inner_weight e hw₀ hi) (away_weight e hv₀ ho) hf hf' d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
