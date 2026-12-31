module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Profile
import Mathlib.Tactic.Linarith

/-! A geometric bracket for one reading. The common middle base
contains the original profile and all the already read part on
the moving side. The exterior comparisons can use smaller disks
at a slightly displaced center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real Biarc Wing Bridge
open Strong.Hinge (arc)
open Pivot.Tent (score_order)

def slab (f : Frame) (R s : ℝ) := f.disk R ∩ profile f s

theorem slab_open (f : Frame) (R s : ℝ) : IsOpen (slab f R s) :=
  (f.disk_open _).inter (profile_open _ _)

def common (P : Set ℂ) (f : Frame) (R s : ℝ) :=
  slab f R s ∪ ((P ∩ f.disk R) ∩ gate f 0)

def lower (P : Set ℂ) (f g : Frame) (R s w b : ℝ) (p : ℝ × ℝ) :=
  common P f R s ∪ g.lower p w b

def upper (P Q : Set ℂ) (f g : Frame) (R w b : ℝ) (q : ℝ × ℝ) :=
  ((P ∪ Q) ∩ f.disk R) ∪ g.lower q w b

structure Bracket (P Q X : Set ℂ) (f g : Frame) (R s d w b : ℝ) (p q : ℝ × ℝ) : Prop where
  anchor : -(3/4:ℝ) ≤ f.base 0
  visible : -(3/4:ℝ) ≤ g.base 0
  size : R ≤ 1/100
  width : 2*w ≤ 1/100
  small : g.disk (2*w) ⊆ f.disk R
  floor : slab f R s ⊆ P
  before : g.lower p w b ⊆ P
  after : g.lower q w b ∩ gate f 0 ⊆ P
  remote : Disjoint (Q ∩ f.disk R) (gate f 0)
  moving : X ⊆ gate f 0
  disk : X ⊆ g.disk (2*w)
  read : ((P ∩ f.disk R) ∩ gate f 0) ∪ X ⊆ slab f R (s+d)
  fixed : ∀ z ∈ upper P Q f g R w b q, 0 < coord f (stereo z) → z ∈ arc f 8
  first : (common P f R s ∩ g.disk (2*w)) ∪ X ⊆ g.upper p w b
  last : ((P ∪ Q) ∩ g.disk (2*w)) ∪ X ⊆ g.upper q w b

variable {P Q X : Set ℂ} {f g : Frame} {R s d w b : ℝ} {p q : ℝ × ℝ}

theorem common_open (hp : IsOpen P) (f : Frame) (R s : ℝ) : IsOpen (common P f R s) :=
  (slab_open _ _ _).union ((hp.inter (f.disk_open _)).inter (gate_open _ _))

theorem lower_open (hp : IsOpen P) (f g : Frame) (R s w b : ℝ) (p : ℝ × ℝ) :
    IsOpen (lower P f g R s w b p) :=
  (common_open hp _ _ _).union (g.lower_open _ _ _)

theorem upper_open (hp : IsOpen P) (hq : IsOpen Q) (f g : Frame) (R w b : ℝ) (q : ℝ × ℝ) :
    IsOpen (upper P Q f g R w b q) :=
  ((hp.union hq).inter (f.disk_open _)).union (g.lower_open _ _ _)

namespace Bracket

variable (h : Bracket P Q X f g R s d w b p q)
include h

theorem bottom : common P f R s ⊆ P ∩ f.disk R :=
  union_subset (subset_inter h.floor inter_subset_left) inter_subset_left

theorem initial : lower P f g R s w b p ⊆ P ∩ f.disk R :=
  union_subset h.bottom (subset_inter h.before (fun _ hz => h.small hz.1.1))

theorem mono : lower P f g R s w b p ⊆ upper P Q f g R w b q :=
  h.initial.trans ((inter_subset_inter_left _ subset_union_left).trans subset_union_left)

theorem top : upper P Q f g R w b q ⊆ f.disk R :=
  union_subset inter_subset_right (fun _ hz => h.small hz.1.1)

theorem inside : upper P Q f g R w b q ∩ gate f 0 ⊆ P := by
  rintro z ⟨hz,ht⟩
  rcases hz with hz|hz
  · exact hz.1.resolve_right fun hh => disjoint_left.mp h.remote ⟨hh,hz.2⟩ ht
  exact h.after ⟨hz,ht⟩

theorem apart (ha : Disjoint P X) : Disjoint (upper P Q f g R w b q) X :=
  disjoint_left.mpr fun _ hz hx => disjoint_left.mp ha (h.inside ⟨hz,h.moving hx⟩) hx

theorem entered (hd : 0 ≤ d) : common P f R s ∪ X ⊆ slab f R (s+d) := by
  rw [common,union_assoc]
  exact union_subset (inter_subset_inter_right _ (profile_mono (le_add_of_nonneg_right hd))) h.read

theorem initial_cover : (lower P f g R s w b p ∩ g.disk (2*w)) ∪ X ⊆ g.upper p w b := by
  rintro z (⟨hz,ht⟩|hz)
  · exact hz.elim (fun hh => h.first (.inl ⟨hh,ht⟩)) (fun hh => g.lower_upper _ _ _ hh)
  exact h.first (.inr hz)

theorem finish : (upper P Q f g R w b q ∩ g.disk (2*w)) ∪ X ⊆ g.upper q w b := by
  rintro z (⟨hz,ht⟩|hz)
  · exact hz.elim (fun hh => h.last (.inl ⟨hh.1,ht⟩)) (fun hh => g.lower_upper _ _ _ hh)
  exact h.last (.inr hz)

end Bracket

open UniqueCFT.Entropy.PulseWord.Algebra
open Loop (patch)
open Tip (bends bend)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def pair (e c : ℝ) (z : ℝ × ℝ) :=
  ((bends e z.1 z.2).1+c,bend z.2)

def Pays (X : H) (M : Set ℂ → VonNeumannAlgebra H) (R w t d e : ℝ)
    (B : ℝ × ℝ → ℝ≥0∞) :=
  ∀ z ∈ patch, ∀ P Q Y : Set ℂ, ∀ f g : Frame,
    IsOpen P → IsOpen Q → IsOpen Y → Disjoint P Y → Disjoint P Q → Disjoint Y Q →
    Bracket P Q Y f g R (bend z.2) d w (Frame.width w t) (pair e (-6) z) (pair e 6 z) →
    chargeAt X (M P) (join (M P) (M Y)) (M Q) ≤ B z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
