module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Interval
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Conditional
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace every conditional log ratio along two actual histories by
the local potential difference read in the second law. All constants
except the spatial rate may depend on the input distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (positive record)
open Meet.Taylor (direction table)
open Real (log exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Interval core series total shell remove)

/-- Every layer has its own true potential, with one common budget. -/
structure Supplied {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (k : ℕ) (d D : ℝ) (t : ℕ)
    (p : ℕ → Letters A) (f : ℕ → ∀ r, Word A r → ℝ) : Prop where
  homogeneous : ∀ i, Homogeneous (p i)
  seen : ∀ i < t, Seen ν η (p i)
  potential : ∀ i < t, Potential (homogeneous i) (f i)
  decays : ∀ i < t, Decays (p i) (2*k) d D (f i)

theorem Seen.mono {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {p : Letters A}
    (h : Seen ν ε p) (he : ε ≤ η) : Seen ν η p := by
  obtain ⟨L,P,ha,hs⟩ := h
  exact ⟨L,P,ha,fun j hj i hi => (hs j hj i hi).trans he⟩

theorem Supplied.mono {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε d D : ℝ} {k t : ℕ}
    {p : ℕ → Letters A} {f : ℕ → ∀ r, Word A r → ℝ}
    (h : Supplied ν ε k d D t p f) (he : ε ≤ η) : Supplied ν η k d D t p f :=
  ⟨h.homogeneous,fun i hi => (h.seen i hi).mono he,h.potential,h.decays⟩

def energies {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : ℕ → Letters A) (f g : ℕ → ∀ r, Word A r → ℝ) (r s i : ℕ) :
    Word A (Tree.combine s r) → ℝ :=
  energy (variation (p i) (q i) (f i) (g i)) (Tree.combine s r)

private theorem radius {r s : ℕ} (hs : 2 ≤ s) :
    3*Tree.combine (s/2) r ≤ 2*Tree.combine s r := by
  have hw : r ≤ width r := by unfold width; omega
  have h₁ : 3*(s/2) + 1 ≤ 2*s := by omega
  have h₂ := Nat.mul_le_mul_right (width r) h₁
  unfold Tree.combine
  rw [Nat.add_mul,one_mul] at h₂
  linarith only [h₂,hw]

private theorem enlarge (r s : ℕ) :
    1+(Tree.combine s r:ℝ) ≤ (width r:ℝ)*(1+(s:ℝ)) := by
  have hr : 1+(r:ℝ) ≤ (width r:ℝ) := by
    unfold width
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  unfold Tree.combine
  push_cast
  linarith only [hr]

theorem reduce {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ (N₀ : ℕ) (C₀ : ℝ), 0 < C₀ → ∀ κ : ℝ, 0 < κ → ∀ r k : ℕ, 2 ≤ k →
      ∀ d₀ > (0:ℝ), ∀ D₀ > (0:ℝ), ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∀ J a : ℕ, 2*k ≤ J →
      ∃ C > (0:ℝ), ∃ b : ℕ, ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {N s t L₀ : ℕ} (h : N ≤ s),
      H*(1+(N:ℝ)+(1-log d)) ≤ s → (s:ℝ) ≤ C₀*(H+3)*(1+(N:ℝ)+(1-log d)) →
      (t:ℝ) ≤ C₀*(1-log d) →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {K : Channel (width r) A} {ε : ℝ} {p q : ℕ → Letters A}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t (2*J) a d p q)
        {f g : ℕ → ∀ r, Word A r → ℝ}, Supplied ν η k d₀ D₀ t p f → Supplied ν η k d₀ D₀ t q g →
        ε ≤ η → ∀ u : Word A N → ℝ,
        mixtureMoment (record (p 0) (q 0) (box N)) (Real.conjExponent (k:ℝ)) u ≤ 1 →
        (∀ x, |u x| ≤ d^(-(N₀:ℝ))) →
        |core hc hκ I.right h t p u - series hc hκ I.right h t u (energies p q f g r s)| ≤
          C*(1+(N:ℝ))^b*d^(7/4:ℝ) := by
  obtain ⟨η,hη,hphys⟩ := physical hν
  obtain ⟨ε₀,C₁,c₁,hε₀,hC₁,hc₁,hsum⟩ := Interior.sum_bound hν
  refine ⟨min η ε₀,lt_min hη hε₀,?_⟩
  intro N₀ C₀ hC₀ κ hκ r k hk d₀ hd₀ D₀ hD₀
  obtain ⟨M,hM,m,c,hc,hcompare⟩ := hphys κ hκ k (by omega) d₀ hd₀ D₀ hD₀
  obtain ⟨M₁,hM₁,hout⟩ := Interior.outside_bound κ r
  let a₀ := max 3 m
  let M₂ := M₁ + M*(width r:ℝ)^m
  have hw : 0 < (width r:ℝ) := by unfold width; positivity
  have hM₂ : 0 < M₂ := by unfold M₂; positivity
  obtain ⟨H₁,hH₁,hrate⟩ := Interior.rate (mul_pos hC₁ hM₂) hc₁ hC₀ N₀ a₀
  obtain ⟨H₂,_,hfar⟩ := far k hc
  refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH J a hJ
  obtain ⟨C,hC,e,hcost⟩ := hcompare J a (by omega)
  obtain ⟨B,hB,b,hfee⟩ := error_sum hC e r hC₀ (hH₁.trans ((le_max_left _ _).trans hH))
  refine ⟨B+2,by positivity,b,?_⟩
  intro d hd hd' N s t L₀ h hlo hhi ht A _ _ _ _ K ε p q hK hκ' I f g hf hg hε u hu hu'
  have hfloor : 0 ≤ 1+(N:ℝ)+(1-log d) := by
    linarith only [Real.log_nonpos hd.le hd',Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨hN,hs,h₁,h₂,hb⟩ := hrate hd hd' N s t (Nat.cast_nonneg _) ht
    ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hH) hfloor).trans hlo)
  obtain ⟨_,hvis⟩ : Temporal.Realized ν hK (q 0) ε L₀ t := I.initial
  let n := Tree.combine s r
  let W := shell r (s/2) s
  let g₁ := fun i => direction (p i) (q i) W
  let g₂ := fun i => wall (p i) (q i) (Tree.combine (s/2) r) n (f i) (g i)
  have hx : 1 ≤ 1+(s:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hn : (s:ℝ) ≤ n := Nat.cast_le.mpr (Tree.le_combine s r)
  have hp (i : ℕ) (hi : i < t) := hcost (I.left i) (I.right i) (hf.homogeneous i)
    (hg.homogeneous i) (m := Tree.combine (s/2) r) (n := n)
    ((hf.seen i hi).mono (min_le_left _ _)) ((hg.seen i hi).mono (min_le_left _ _))
    (radius (by omega)) ((show 4 ≤ s by omega).trans (Tree.le_combine s r))
    (hf.potential i hi) (hf.decays i hi) (hg.potential i hi) (hg.decays i hi)
    (I.small i hi.le) hd'
  have hg₁ (i : ℕ) (_ : i < t) : Meet.Mixing.second (q i) W (g₁ i) ≤ M₂*(1+(s:ℝ))^a₀ :=
    (hout hκ (I.left i) (I.right i) _ _).trans (mul_le_mul
      (le_add_of_nonneg_right (by positivity)) (pow_le_pow_right₀ hx (le_max_left _ _))
      (by positivity) hM₂.le)
  have hg₂ (i : ℕ) (hi : i < t) : Meet.Mixing.second (q i) W (g₂ i) ≤ M₂*(1+(s:ℝ))^a₀ := by
    refine (hp i hi).1.trans ?_
    calc
      _ ≤ M*((width r:ℝ)*(1+(s:ℝ)))^m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (enlarge r s) m) hM.le
      _ = M*(width r:ℝ)^m*(1+(s:ℝ))^m := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hM₁.le)
        (pow_le_pow_right₀ hx (le_max_right _ _)) (by positivity) hM₂.le
  have hscreen (g₀ : ℕ → (↥W → A) → ℝ)
      (hg₀ : ∀ i < t, Meet.Mixing.second (q i) W (g₀ i) ≤ M₂*(1+(s:ℝ))^a₀) :=
    (hsum hK hκ' I.right p h u g₀ hN h₁ h₂ (by positivity : 0 ≤ d^(-(N₀:ℝ))) hu'
      (hε.trans (min_le_right _ _)) hM₂.le hg₀ (fun i hi => (I.step i hi).2)
      hvis I.visits).trans hb
  let E := error C e n d
  have hreplace := Interior.substitute hK hκ' I.right h u (fun i hi => (I.step i hi).2) hk hu
    g₂ (energies p q f g r s) (error_nonneg hC e n d) (fun i hi => (hp i hi).2.trans
      (error_power (by omega) hJ hC hd hd' e n (hfar H ((le_max_right _ _).trans hH) hd hd' N n
        (hlo.trans hn))))
  have hpay := hfee N s (Nat.cast_nonneg t) hd hd' hhi ht
  have hsmall : d^2 ≤ (1+(N:ℝ))^b*d^(7/4:ℝ) := by
    have h₀ : d^2 ≤ d^(7/4:ℝ) := by
      rw [← Real.rpow_ofNat d 2]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)
    exact h₀.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hs₁ := abs_le.mp (hscreen g₁ hg₁)
  have hs₂ := abs_le.mp (hscreen g₂ hg₂)
  have hs₃ := abs_le.mp (hreplace.trans hpay)
  change |total hK hκ' I.right h t p u g₁ - _| ≤ _
  exact abs_le.mpr ⟨by linarith only [hs₁.2,hs₂.1,hs₃.1,hsmall],
    by linarith only [hs₁.1,hs₂.2,hs₃.2,hsmall]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
end
