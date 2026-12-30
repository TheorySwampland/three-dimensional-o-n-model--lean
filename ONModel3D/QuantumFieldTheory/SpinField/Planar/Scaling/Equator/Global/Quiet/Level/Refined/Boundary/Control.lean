module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When comparing two grids only readings on small windows meeting
the edge matter. Each such window is also small in the coordinates
of the other grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Finset
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

variable {w : Window} {r : ℝ}

open Refined.Refinement (Ignores)
variable [Fintype ι] {K : Finset (ℕ × ℕ × ℕ)}

def Fits (p q : Grid ι) (X : Finset ι) (l : ℕ) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ¬p.separated i j → nearby q (q.x.label i,q.y.label i,q.z.label i) l j

theorem Fits.contains (h : Fits p q X l) (hw : crosses p E X w) (S : Finset ι) :
    ∃ c, ∀ i ∈ keep p w S ∩ X, nearby q c l i := by
  obtain ⟨i,hi⟩ := hw.1
  obtain ⟨hi₁,hi₂⟩ := mem_inter.mp hi
  refine ⟨(q.x.label i,q.y.label i,q.z.label i),fun j hj => ?_⟩
  obtain ⟨hj₁,hj₂⟩ := mem_inter.mp hj
  exact h _ hi₂ _ hj₂ (close hi₁ hj₁)

def Local (p q : Grid ι) (E X : Finset ι) (f : Finset ι → ℝ) (r : ℝ) : Prop :=
  ∀ w, crosses p E X w → ∀ T ∈ ({E,Eᶜ,∅,univ} : Finset (Finset ι)),
    Paid q (keep p w T ∩ X) f r

def multiplier (d l : ℕ) : ℝ := count d ^ 3 * (4*factor l)

theorem multiplier_pos (d l : ℕ) : 0 < multiplier d l := by
  have h₁ := count_pos d
  have h₂ := factor_pos l
  unfold multiplier
  positivity

theorem control (h : Covers p E X K d) (hk : Fits p q X l) (hf : Ignores X f) (hr : 0 ≤ r)
    (hm : Local p q E X f r) :
    |edge (p.project (q.energy f)) E| ≤ K.card * multiplier d l * r := by
  have he := hf.energy q
  have hn := factor_pos l
  have hh (w) (hw : crosses p E X w) (T) (ht : T ∈ ({E,Eᶜ,∅,univ} : Finset (Finset ι))) :
      |q.energy f (keep p w T)| ≤ factor l * r := by
    obtain ⟨c,hc⟩ := hk.contains hw T
    rw [← he (keep p w T)]
    exact (hm _ hw _ ht).bound hc hr
  refine (bound h he (by positivity : 0 ≤ factor l*r) hh).trans_eq ?_
  unfold multiplier count
  ring

theorem compare {L : Finset (ℕ × ℕ × ℕ)} (h : Covers p E X K d) (k : Covers q E X L d)
    (hp : Fits p q X l) (hq : Fits q p X l) (hf : Ignores X f) (hr : 0 ≤ r)
    (hm : Local p q E X f r) (hn : Local q p E X f r) :
    |edge (q.project (p.energy f)) E - edge (p.project (q.energy f)) E| ≤
      (K.card + (L.card:ℝ)) * multiplier d l * r := by
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (control k hq hf hr hn) (control h hp hf hr hm)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
