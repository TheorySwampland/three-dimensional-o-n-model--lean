module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Raw

/-! A new reading is a conditional expectation of a single-letter
indicator. The prefix is a class of records, including all previous grades. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)
open History (Stage origin atIndex Disclosure)
open Real (log)
open scoped Classical

variable {X : Type} {V : Finset Site} {δ ρ : ℝ}

section

def priorClass (s : Stage X) (S : Finset Site) (x : ↥V → X) : Set (↥V → X) :=
  {y | s.agree S y x}

theorem same_class (s : Stage X) (S : Finset Site) (x y : ↥V → X) :
    priorClass s S y = priorClass s S x ↔ s.agree S y x := by
  refine ⟨fun he => show y ∈ priorClass s S x from he ▸
    (show y ∈ priorClass s S y from s.self S y),fun he => ?_⟩
  ext z
  exact ⟨fun hz i => ⟨s.old.trans (hz i).1 (he i).1,
    fun hi => s.now.trans ((hz i).2 hi) ((he i).2 hi)⟩,
    fun hz i => ⟨s.old.trans (hz i).1 (s.old.symm (he i).1),
    fun hi => s.now.trans ((hz i).2 hi) (s.now.symm ((he i).2 hi))⟩⟩

def revealed (s : Stage X) (v : ↥V) (c : X) (y : ↥V → X) : ℝ :=
  if s.read (y v) c then 1 else 0

variable [Fintype X] {p q : Law (↥V → X)}

def quotient (s : Stage X) (p : Law (↥V → X)) (v : ↥V) (S : Finset Site) (x : ↥V → X) :=
  s.prob p x (insert v.val S) / s.prob p x S

theorem conditional_rate (s : Stage X) (p : Law (↥V → X)) (v : ↥V)
    (S : Finset Site) (x : ↥V → X) :
    quotient s p v S x = expect p (priorClass s S) (revealed s v (x v)) x := by
  rw [quotient,expect_eq,weight_indicator,Meet.Prefix.collect,sum_filter]
  refine congrArg₂ (· / ·) ?_ ?_
  · unfold History.Stage.prob Law.mean
    refine sum_congr rfl fun y _ => ?_
    simp only [same_class,inserted,revealed]
    by_cases h : s.agree S y x <;> simp [h]
  simp only [History.Stage.prob,same_class]

theorem quotient_log (s : Stage X) (p : Law (↥V → X)) (v : ↥V)
    (S : Finset Site) (x : ↥V → X) :
    -log (quotient s p v S x) = log (s.prob p x S) - log (s.prob p x (insert v.val S)) := by
  rw [quotient,Real.log_div (s.pos _ _ _).ne' (s.pos _ _ _).ne',neg_sub]

end

/-! Sum over possible letters at one site only. No denominator
depending on the length of the word occurs in the estimate. -/

section

variable [Fintype X] {p q : Law (↥V → X)}

theorem ratio_error (s : Stage X) (v : ↥V) (S : Finset Site)
    (hd : 0 ≤ δ) (h : Near p q δ) :
    p.mean (fun x => |quotient s p v S x - quotient s q v S x|) ≤
      Fintype.card X * (2*δ) := by
  let f (c : X) (x : ↥V → X) := |expect p (priorClass s S) (revealed s v c) x -
    expect q (priorClass s S) (revealed s v c) x|
  have he (c : X) : p.mean (f c) ≤ 2*δ := by
    have hg : ∀ y, |revealed s v c y| ≤ 1 := fun y => by unfold revealed; split <;> simp
    have hu : Near p q (δ^1) := by rwa [pow_one]
    simpa only [f,pow_one,mul_one] using
      (hu.expectation (by decide) hd zero_le_one hg (priorClass s S)).bound
  refine le_trans (b := p.mean fun x => ∑ c, f c x) (p.mean_mono fun x => ?_) ?_
  · rw [conditional_rate,conditional_rate]
    exact single_le_sum (f := fun c => f c x) (fun _ _ => abs_nonneg _) (mem_univ (x v))
  rw [p.mean_sum univ f]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun c _ => he c)

theorem log_ratio_error (s : Stage X) (v : ↥V) (S : Finset Site)
    (hd : 0 ≤ δ) (h : Near p q δ) (hr : 0 < ρ)
    (hp : ∀ x, ρ ≤ quotient s p v S x) (hq : ∀ x, ρ ≤ quotient s q v S x) :
    p.mean (fun x => |-log (quotient s p v S x) - -log (quotient s q v S x)|) ≤
      ρ⁻¹ * (Fintype.card X * (2*δ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ratio_error s v S hd h) (inv_nonneg.mpr hr.le))
  rw [← p.mean_const_mul]
  refine p.mean_mono fun x => ?_
  rw [neg_sub_neg,abs_sub_comm,← div_eq_inv_mul]
  exact StatisticalMechanics.PhaseDiagram.Quenched.abs_log_sub_log_le hr (hp x) (hq x)

end

/-! Transfer the replacement lower bound for the complete experiment
to the history on the smaller box. No intermediate Markov property is used. -/

section

open Reference
open Recovery.Letter (Word)

def Protected [Fintype X] {n : ℕ} (P : Law (Word X n)) (l : List (Stage X)) (j : ℕ) (ρ : ℝ) : Prop :=
  ∀ (a : Fin l.length) (t : Tile.Residue j (n+1)) x,
    ρ ≤ quotient (atIndex l a) P (origin n)
      (Phase.before j (box n) 0 (Phase.lift t + 0)) x

open Reference Carrier
open Recovery.Letter (Word)
open Tile (Sample record experiment format joint θ Residue)
open Critical.Cut (box_subset)
open Recovery.Layer.Band.Tree (combine)

variable {A U B : Type} [Fintype U] [Nonempty U] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {m n j k : ℕ}
    {b : U → B} {l : List (Stage (Word A m × U))}
    {K : Word A m → Law U} {κ : ℝ}

theorem protected_of (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hl : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (j n : ℕ) :
    Protected (historyLaw hp K n) l j (Tile.floor A U m κ δ) := by
  intro a t x
  let R := n+1
  have hn : n ≤ 8*R := by unfold R; omega
  let h := Tile.contain m (Nat.succ_pos n)
  let i : Draw.Cell R := origin (8*R)
  let f := fun k => fun _ : Word A k => (0:ℝ)
  let W := format h l b K (Tile.phase j R l.length)
  let J := joint h hp K b (θ j R) l (Tile.phase j R l.length) f j 0 0
  have hw : Trace.window n i.val ⊆ box (8*R) := by
    change StatisticalMechanics.move 0 (box n) ⊆ _
    rw [Tier.move_zero]
    exact box_subset hn
  have hv : Image J.Q (historyLaw hp K n) (view W hw) :=
    (Tile.both h hp K).comp (history_crop hp hh hw K)
  obtain ⟨y,rfl⟩ := hv.surj x
  have hf : Tile.floor A U m κ δ ≤ W.rate J j n t (a,i) y :=
    floors h hp hd hκ hl hδ hK t (a,i) n y
  let S := Phase.before j (box n) 0 (Phase.lift t + 0)
  have he : -log (W.rate J j n t (a,i) y) =
      -log (quotient (atIndex l a) (historyLaw hp K n) (origin n) S (view W hw y)) :=
    (rate_change (J := J) (W := W) (i := i) (l := l) hd rfl hw hv j t a y).trans
      (quotient_log _ _ (origin n) S _).symm
  have hx := congrArg Real.exp (neg_injective he)
  rw [Real.exp_log ((Tile.floor_pos hκ hδ).trans_le hf),quotient,
    Real.exp_log (div_pos (History.Stage.pos ..) (History.Stage.pos ..))] at hx
  exact hf.trans_eq hx

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
