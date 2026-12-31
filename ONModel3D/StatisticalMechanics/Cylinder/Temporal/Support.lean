module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Definition
import Mathlib.Tactic

/-! Centered representatives in time, and both signs of each real
transverse pair. Distinct entries remain distinct at every sufficiently
large width, independently of the temporal cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}

abbrev Slot (S : Finset Label) := Option (↥S × Bool)

def spatial : Slot S → Momentum
  | none => 0
  | some (k,_) => k.val.val.val

def forward : Slot S → Bool
  | none => false
  | some (_,b) => b

def label (v : Slot S) := if forward v then spatial v else -spatial v

def point (L : ℕ+) (M : ℕ) (v : Slot S) (j : ℤ) : Box L M :=
  if forward v then residue L M (j,spatial v) else -residue L M (j,spatial v)

theorem label_injective (S : Finset Label) : Function.Injective (label (S := S)) := by
  have he (k : ↥S) (b : Bool) : label (some (k,b)) =
      (Mehler.signed (fun k : Label => k.val) (k.val,b)).val := by
    cases b <;> rfl
  have h₀ : label (S := S) none = 0 := by simp [label,forward,spatial]
  rintro (_|⟨k,b⟩) (_|⟨l,c⟩) h
  · rfl
  · rw [h₀,he] at h
    exact (Subtype.property (Mehler.signed (fun k : Label => k.val) (l.val,c)) h.symm).elim
  · rw [h₀,he] at h
    exact (Subtype.property (Mehler.signed (fun k : Label => k.val) (k.val,b)) h).elim
  rw [he,he] at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Mehler.labels.injective (Subtype.ext h))
  rw [show k = l from Subtype.ext h₁,h₂]

def Fits (L : ℕ+) (S : Finset Label) : Prop :=
  ∀ v : Slot S, Admissible L (some (spatial v)) ∧ Admissible L (some (label v))

theorem fits (S : Finset Label) : ∀ᶠ L in widths, Fits L S := by
  refine eventually_all.mpr fun v => ?_
  filter_upwards [Shape.eventually_fundamental 1 (0,spatial v),
    Shape.eventually_fundamental 1 (0,label v)] with _ h h'
  exact ⟨h.2,h'.2⟩

def clock {n : ℕ} [NeZero n] (x : ZMod n) : ℤ := -(-x).valMinAbs

theorem clock_cast {n : ℕ} [NeZero n] (x : ZMod n) : (clock x : ZMod n) = x := by
  simp [clock]

def times (L : ℕ+) (M : ℕ) [NeZero M] : Finset ℤ :=
  Finset.univ.image (clock (n := M * L.val))

theorem times_iff {j : ℤ} : j ∈ times L M ↔
    -(↑(M * L.val) : ℤ) ≤ 2 * j ∧ 2 * j < ↑(M * L.val) := by
  rw [times,Finset.mem_image]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact (Shape.fundamental_represent (L := L) (r := M) (y,0,0)).1
  intro h
  have hh : fundamental L M (j,0) := ⟨h,(Shape.fundamental_zero L M).2⟩
  exact ⟨j,Finset.mem_univ _,congrArg Prod.fst (Shape.represent_residue hh)⟩

theorem contains (M : ℕ) [NeZero M] (B : Finset ℤ) : ∀ᶠ L in widths, B ⊆ times L M := by
  have h : ∀ᶠ L in widths, ∀ j ∈ B, fundamental L M (j,0) :=
    (eventually_all_finset B).mpr fun j _ => Shape.eventually_fundamental M _
  exact h.mono fun _ h _ hj => times_iff.mpr (h _ hj).1

theorem Fits.fundamental {v : Slot S} {j : ℤ} (h : Fits L S) (hj : j ∈ times L M) :
    fundamental L M (j,spatial v) :=
  ⟨times_iff.mp hj,(h v).1⟩

theorem Fits.injective (h : Fits L S) {v w : Slot S} {j l : ℤ}
    (hj : j ∈ times L M) (hl : l ∈ times L M) (hp : point L M v j = point L M w l) :
    v = w ∧ j = l := by
  have hs (a : Slot S) (x : ℤ) :
      (point L M a x).2 = ((label a 0 : ZMod L.val), (label a 1 : ZMod L.val)) := by
    unfold point label
    split <;> simp [residue]
  have hsp := congrArg Prod.snd hp
  rw [hs,hs] at hsp
  have hr : residue L M (0,label v) = residue L M (0,label w) := Prod.ext rfl hsp
  have hsv : Shape.fundamental L M (0,label v) := ⟨(Shape.fundamental_zero L M).1,(h v).2⟩
  have hsw : Shape.fundamental L M (0,label w) := ⟨(Shape.fundamental_zero L M).1,(h w).2⟩
  have he := congrArg (Shape.represent L M) hr
  rw [Shape.represent_residue hsv,Shape.represent_residue hsw] at he
  obtain rfl := label_injective S (Prod.mk.inj he).2
  have he' : residue L M (j,spatial v) = residue L M (l,spatial v) := by
    unfold point at hp
    split at hp
    · exact hp
    exact neg_injective hp
  have H := congrArg (Shape.represent L M) he'
  rw [Shape.represent_residue (h.fundamental (v := v) hj),Shape.represent_residue (h.fundamental (v := v) hl)] at H
  exact ⟨rfl,(Prod.mk.inj H).1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
