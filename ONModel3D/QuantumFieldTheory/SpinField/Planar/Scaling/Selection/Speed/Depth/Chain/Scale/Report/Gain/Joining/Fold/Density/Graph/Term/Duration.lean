module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Duration

/-! Intersect the symmetric signed window with the actual time progression of a single arm. The period offset appears inside the division that determines the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


open Network.Flow (Hulled Tuning)
variable {ι : Type} [MeasurableSpace ι]
    {V V' : Hulled → Prop}

open Flow.Room (tag)
open Network.Flow.Joint.Density (bridgeMatrix)
open Meet.Resolvent (Sequence)
variable {o : F.Tables} {α : Wide}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

open PowerSeries (C)

open Frame (Place)
open Flow.Room (Opens Terminal)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

variable [Fintype ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {H : Flow.Family → ℝ}
    (s : F.Solvable ι N r o H) {δ θ : ℝ}
    {J : ℕ → ℝ} {d : ℕ → X}

open Relay.Era.Middle.Integral (duration)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem time_mem (F : Frame κ) {b : ℕ} {p : Hulled}
    (hp : F.octave p.2.2.val ≤ (b:ℤ)) (l₀ : ℕ) :
    armTime F p l₀ ∈ Icc (-(b:ℤ)) (b:ℤ) ↔
      l₀ ∈ range (duration F b (F.octave p.2.2.val)) := by
  rw [armTime,Time.index,mem_Icc,mem_range,duration,← Nat.succ_le_iff,
    Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero F.long_pos),Nat.mul_comm _ F.long]
  change (-(b:ℤ) ≤ F.octave p.2.2.val - ↑(F.long*(l₀+1)) ∧
    F.octave p.2.2.val - ↑(F.long*(l₀+1)) ≤ ↑b) ↔
    F.long*(l₀+1) ≤ ((b:ℤ)+F.octave p.2.2.val).toNat
  have hl : 0 < F.long * (l₀+1) := Nat.mul_pos (Nat.pos_of_ne_zero F.long_pos) (Nat.succ_pos l₀)
  omega

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem time_sum {B : Type} [AddCommMonoid B] (F : Frame κ)
    {p : Hulled} {b : ℕ} (hp : F.octave p.2.2.val ≤ (b:ℤ))
    (f : ℤ → B)
    (hz : ∀ j, armTime F p (Time.back F.long (F.octave p.2.2.val) j) ≠ j → f j = 0) :
    ∑ j ∈ Icc (-(b:ℤ)) (b:ℤ), f j =
      ∑ l₀ ∈ range (duration F b (F.octave p.2.2.val)), f (armTime F p l₀) := by
  let u := F.octave p.2.2.val
  let D := range (duration F b u)
  have h : Function.LeftInverse (Time.back F.long u) (armTime F p) :=
    Time.back_index F.long_pos u
  have hs : D.image (armTime F p) ⊆ Icc (-(b:ℤ)) (b:ℤ) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (time_mem F hp i).mpr hi
  refine Eq.trans (sum_subset hs ?_).symm (sum_image h.injective.injOn)
  intro j hj hnot
  refine hz j fun he => hnot (mem_image.mpr ⟨_,?_,he⟩)
  exact (time_mem F hp _).mp (he.symm ▸ hj)

def response (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (u m : ℕ) (x : X) (a : ℤ) (l₀ : ℕ)
    (i : ι) (p : Hulled) :=
  raw s (Read.word o α R q u m x a)
    (fun t => Arm.inverse (bridgeMatrix F (Read.word o α R q u m x (a+t)) 0))
    (fun t => Ratio.factor o α R q u m x (a+t) N.finer) l₀ i p

theorem duration_sum (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (u m : ℕ) (x y : X) (a : ℤ) (b : ℕ) (p : Hulled)
    (hp : F.octave p.2.2.val ≤ (b:ℤ)) :
    packet s α R q U u m x y a b p =
      ∑ l₀ ∈ range (duration F b (F.octave p.2.2.val)), ∑ i,
        response s α R q u m x a l₀ i p * columnAt R U u x y (armTime F p l₀+a) i := by
  rw [packet]
  refine Eq.trans (time_sum F hp _ ?_) (sum_congr rfl fun l₀ _ => sum_congr rfl fun i _ => ?_)
  · intro j hj
    exact sum_eq_zero fun i _ => by simp only [incident,ite_eq_right hj,zero_mul]
  have he : Time.back F.long (F.octave p.2.2.val) (armTime F p l₀) = l₀ :=
    Time.back_index F.long_pos (F.octave p.2.2.val) l₀
  simp only [incident,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
