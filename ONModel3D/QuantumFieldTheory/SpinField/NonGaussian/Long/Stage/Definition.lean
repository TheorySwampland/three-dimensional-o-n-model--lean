module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Mean

/-! A stage is the original experiment at a particular long interval. Its finite partition is indexed by the nonempty parent cells. Each cell carries the actual first cut and the old weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical

structure Stage (Λ : Finset Site) where
  K : ℝ
  δ : ℝ
  k₀ : ℕ
  k : ℕ
  J : ℕ
  old : List Segment
  s : Segment
  later : List Segment
  r : ℝ
  start : ↥Λ
  ends : Finset ↥Λ

namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

variable (z)

def layer (x : ↥Λ) : Layer := ⟨z.K,z.δ,z.k₀,z.k,z.J,z.old,z.s,x.val⟩
def schedule := z.old ++ z.s :: z.later
def screens : Event ↥Λ Table := events Subtype.val z.K 3 z.δ z.k₀ z.k z.schedule
def parentSet (x : ↥Λ) := cell Subtype.val z.s z.ends x
def hit (x : ↥Λ) := parent Subtype.val z.K z.s x
abbrev Ticket (x : ↥Λ) := Entry (z.hit x)
def prior (x : ↥Λ) (e : z.Ticket x) := Height.weight z.r z.old z.screens x (e.word [])
def tiles := z.ends.image fun b => tile z.s.v b.val
def pick (i : ↥z.tiles) : ↥Λ := (Finset.mem_image.mp i.property).choose

def incomingMass := total law z.ends (ordinary G 1 z.start) (Height.weight z.r z.old z.screens)
def outgoingMass := total law z.ends (ordinary G 1 z.start)
  (Height.weight z.r (z.old ++ [z.s]) z.screens)

abbrev Reading := ∀ x : ↥Λ, z.Ticket x → (↥Λ → ℝ) → ℝ≥0∞

def atCell (f : z.Reading) (x : ↥Λ) : ℝ≥0∞ :=
  ∑' e : z.Ticket x, arrival G 1 z.start e.val.2 e.val.1 (fun t => f x e (t 0))

def sum (f : z.Reading) := ∑ i : ↥z.tiles, z.atCell f (z.pick i)

def startRow : z.Reading := fun x e q =>
  (∫⁻ ω, z.prior x e ω ∂law) * row G q e.val.2 (z.parentSet x) 1

def passRow (j : ℕ) : z.Reading := fun x e q =>
  (z.layer x).tested (z.prior x e) q e.val.2 j

def coneRow (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ) (j ℓ : ℕ) : z.Reading :=
  fun x e q => (z.layer x).escaped ν V c j ℓ (z.prior x e) q e.val.2

def P (j : ℕ) := z.sum (z.passRow j)
def cone (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ) (j ℓ : ℕ) :=
  z.sum (z.coneRow ν V c j ℓ)

structure Valid : Prop where
  large : 8 ≤ z.K
  positive : 0 < z.δ
  short : 0 < z.k₀
  long : 0 < z.k
  small : z.δ + 1/(z.k₀:ℝ)^2 ≤ 1/1000000
  kind : z.s.long = true
  ordered : ∃ X η N, Admissible X η z.k₀ z.k z.J N z.schedule

variable {z}

theorem pick_mem (i : ↥z.tiles) : z.pick i ∈ z.ends :=
  (Finset.mem_image.mp i.property).choose_spec.1

theorem pick_tile (i : ↥z.tiles) : tile z.s.v (z.pick i).val = i.val :=
  (Finset.mem_image.mp i.property).choose_spec.2

theorem Valid.layer (h : z.Valid) (x : ↥Λ) : (z.layer x).Valid := by
  obtain ⟨X,η,N,hL⟩ := h.ordered
  exact ⟨h.large,h.positive,h.short,h.long,h.small,h.kind,
    X,η,N,hL.sublist ((List.Sublist.refl z.old).append (List.singleton_sublist.mpr List.mem_cons_self))⟩

theorem Valid.old (h : z.Valid) (x : ↥Λ) (e : z.Ticket x) :
    (z.layer x).Old (z.prior x e) := by
  obtain ⟨X,η,N,hL⟩ := h.ordered
  refine ⟨measurable_weight fun _ _ => measurable_events ..,fun i _ ω v => ?_⟩
  exact prior_update (loc := Subtype.val) (K := z.K) (A := 3) (δ := z.δ) (r := z.r)
    (b := x) (w := e.word []) hL h.short h.long (Nat.sub_le z.s.v i) ω v

theorem Valid.before (h : z.Valid) (hb : b ∈ z.parentSet x) (e : z.Ticket x)
    (v : List ↥Λ) (ω : Table) :
    Height.weight z.r z.old z.screens b (e.word v) ω = z.prior x e ω := by
  obtain ⟨X,η,N,hL⟩ := h.ordered
  exact incoming_cut (A := 3) (δ := z.δ) (r := z.r) (ω := ω)
    (x := x) (b := b) (K := z.K) hL h.short h.long ((by norm_num : (2:ℝ) ≤ 8).trans h.large)
    (Finset.mem_filter.mp hb).2 e v

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
