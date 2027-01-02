module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
import Mathlib.Tactic.Positivity

/-! A measured table has separate requirements for the size of its indices and for the range of its exact Taylor readings. A signed insertion may have a very large layer number without using any of the available decay in that number. -/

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


structure Budget (P : Type) [MeasurableSpace P] where
  cost : P → ℝ
  measurable : Measurable cost
  span : P → ℝ
  valid : P → Prop

def Budget.fee (D : Budget P) (ε : ℝ) (p : P) := exp (-(ε * D.cost p))

theorem Budget.fee_pos (D : Budget P) (ε : ℝ) (p : P) : 0 < D.fee ε p :=
  Real.exp_pos _

theorem Budget.measurable_fee (D : Budget P) (ε : ℝ) : Measurable (D.fee ε) :=
  (measurable_const.mul D.measurable).neg.exp

abbrev Sample (X P : Type) := ℕ → ℕ → X → P → Direction

def Recorded (l : Filter ℕ) (w : ℕ → ℝ) (D : Budget P) (ε : ℝ)
    (A : Family ℕ X (Table.Map P)) (T : Sample X P) :=
  ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ x p, D.valid p → D.span p ≤ B * window w s →
    A s i (fun _ => x) p = D.fee ε p * coeff i (T s n x p)

def Mobile (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X (Table.Map F.Tone)) (D : Budget P)
    (K : Table.Map F.Tone → P → ℝ) (T : Sample X P) :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ (A Z : Family ℕ X (Table.Map P)) (W : Table.Map F.Tone → Table.Map P),
      BoundedCoeff l A ∧ Evaluates l w q W Z ∧ Modulo l w v A Z ∧
      (∀ z p, W z p = D.fee ε p * K z p) ∧ Recorded l w D ε A T

variable {D : Budget P} {K H : Table.Map F.Tone → P → ℝ} {T U : Sample X P}

theorem Mobile.congr (h : Mobile l w v q D K T) (he : ∀ z p, K z p = H z p)
    (ht : ∀ s n x p, D.valid p → T s n x p = U s n x p) :
    Mobile l w v q D H U := by
  intro ε hε
  obtain ⟨A,Z,W,hA,hZ,hm,hs,hr⟩ := h hε
  refine ⟨A,Z,W,hA,hZ,hm,fun z p => (hs z p).trans (congrArg _ (he z p)),?_⟩
  intro B
  filter_upwards [hr B] with s h' n i hi x p hp hd
  rw [← ht s n x p hp,h' n i hi x p hp hd]

def signed (g : P → ℤ) (hg : Measurable g) : Budget P where
  cost p := |(g p:ℝ)|
  measurable := (measurable_of_countable (fun i : ℤ => |(i:ℝ)|)).comp hg
  span p := |(g p:ℝ)|
  valid _ := True

theorem fee_int (ε : ℝ) (i : ℤ) :
    exp (-ε) ^ i.natAbs = exp (-(ε * |(i:ℝ)|)) := by
  rw [← Real.exp_natCast_mul,Nat.cast_natAbs,Int.cast_abs,mul_neg,mul_comm]

theorem mobile_source {g : P → ℤ} {u : P → ℝ} (hg : Measurable g)
    (h : Line.Source l w v q g u K T) :
    Mobile l w v q (signed g hg) (fun z p => u p * K z p)
      (fun s n x p => PowerSeries.C (u p) * T s n x p) := by
  intro ε hε
  have hξ : exp (-ε) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)⟩
  obtain ⟨A,Z,W,hA,hZ,hm,hs,hr⟩ := h hξ
  refine ⟨A,Z,W,hA,hZ,hm,?_,?_⟩
  · intro z p
    rw [hs,fee_int,mul_assoc]
    rfl
  intro B
  filter_upwards [hr B] with s h' n i hi x p _ hp
  rw [h' n i hi x p hp,fee_int,mul_assoc,PowerSeries.coeff_C_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
