module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Duration
import Mathlib.Tactic.Linarith

/-! Reindex the physical convolution by the actual length of the arm. On every simultaneous logarithmic window a testNorm error on the measured upper entries gives an arbitrarily small error on every retained coefficient. -/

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

open WordJet (testNorm)
open Relay.Era.Middle.Integral (duration)
variable {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem duration_bound (F : Frame κ) {b : ℕ} {t : ℤ} (ht : t ≤ (b:ℤ)) :
    duration F b t ≤ b+b :=
  (Nat.div_le_self _ _).trans (by omega)

theorem exact_response (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (u n : ℕ) (x y : X) (a : ℤ) (b : ℕ) (p : Hulled) (k : ℕ)
    (hp : F.octave p.2.2.val ≤ (b:ℤ)) :
    coeff k (packet s α R q U u n x y a b p) =
      contraction (fun j i => response s α R q u n x a j i p)
        (fun j d i => Density.Phase.column R U (armTime F p j+a) u d (fun _ => x) y i)
        (duration F b (F.octave p.2.2.val)) k := by
  rw [duration_sum s α R q U u n x y a b p hp,map_sum,contraction,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    columnAt,PowerSeries.coeff_mk]
  rw [sum_comm]

theorem accurate (α : Wide) (q : Family ℕ X (Table.Map F.Tone))
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v)
    (hf : Period.Forward l w J R v)
    (hu : BoundedCoeff l U) (ht : Translates l w d U (fun t => U (t+1)))
    (k M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ m : ℕ, ∀ᶠ t in l, ∀ n : ℕ, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ a : ℤ, |(a:ℝ)| ≤ B * window w t → ∀ b : ℕ, (b:ℝ) ≤ B * window w t →
      ∀ p : Hulled, F.octave p.2.2.val ≤ (b:ℤ) →
      let z := duration F b (F.octave p.2.2.val)
      ∀ T : ℕ → ι → Direction, (∀ j < z, ∀ i,
        testNorm k 1 (T j i - response s α R q t n x a j i p) ≤ w t^m) →
      ∀ r₀ ≤ k, |contraction T
        (fun j d i => Density.Phase.column R U (armTime F p j+a) t d (fun _ => x) y i) z r₀ -
        coeff r₀ (packet s α R q U t n x y a b p)| ≤ w t^M/2 := by
  obtain ⟨m,h⟩ := buy_contraction ι (hm 1).positive k M hB
  refine ⟨m,?_⟩
  filter_upwards [h,columns hm hf hu ht k (2*B)] with t hb hc n x y hx hy a ha b hh p hp
  intro z T hT r₀ hr
  have hz : (z:ℝ) ≤ 2*B*window w t := by
    refine (Nat.cast_le.mpr (duration_bound F hp)).trans ?_
    rw [Nat.cast_add]
    linarith only [hh]
  rw [exact_response s α R q U t n x y a b p r₀ hp]
  refine hb r₀ hr z hz _ _ _ hT fun j hj e he i => hc e he x y hx hy _ ?_ i
  have hi := mem_Icc.mp ((time_mem F hp j).mpr (mem_range.mpr hj))
  have hh' : |(armTime F p j : ℝ)| ≤ (b:ℝ) := by
    exact_mod_cast abs_le.mpr hi
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_add]
  exact (abs_add_le ..).trans (by linarith only [hh',hh,ha])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
