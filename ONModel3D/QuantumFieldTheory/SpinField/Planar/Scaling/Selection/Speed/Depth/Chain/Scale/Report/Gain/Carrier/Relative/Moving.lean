module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In a moving window it suffices to test the differences of the
local potentials along the later layers. The horizon and all windows
are common to the two histories and to the tested columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (record)
open Meet (PositiveScale)
open Real (log exp conjExponent)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Variation (shifted)
open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Topology

/-- The feedback of the local differences along a finite history. -/
def Tested {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (p : ℕ → Letters A) (f g : ℕ → ∀ r, Word A r → ℝ)
    (k N₀ m t : ℕ) (d U : ℝ) (s : ℕ → ℕ) (h : ∀ N, N ≤ s N) : Prop :=
  ∀ N : ℕ, ∀ u : Word A N → ℝ,
    mixtureMoment (record (p 0) (q 0) (box N)) (conjExponent (k:ℝ)) u ≤ 1 →
    (∀ x, |u x| ≤ d^(-(N₀:ℝ))) →
    |Gain.Interior.series hc hκ hq (h N) t u (energies p q f g r (s N))| ≤ (1+(N:ℝ))^m*U

universe u

theorem moving {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ κ : ℝ, ∀ hκ : 0 < κ, ∀ m k : ℕ, 2 ≤ k →
    ∀ d₀ > (0:ℝ), ∀ D₀ > (0:ℝ), ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∀ J a : ℕ, 2*k ≤ J →
    ∃ C > (0:ℝ), ∃ b : ℕ,
    ∀ {S : LatticeFamily}
      {A I : Type} [Fintype A] [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {q₀ r : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
      {ε d δ τ freq z t : ℝ} {g : I → RealTest}
      {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {l : Filter ℕ} {w : ℕ → ℝ}
      (_ : Rule hν hS h hψ freq δ τ g m z t) (_ : ε ≤ η) (_ : 0 < m) (L h₀ : ℕ)
      (_ : PositiveScale l w) (_ : Reserve l w) (_ : l ≤ atTop)
      (_ : ∀ᶠ n in l, accepted ν g m z t L n)
      {m' : ℕ} (_ : 0 < m') (D : Detector (A × Tag.Bits) X)
      {p : ℕ → ℤ → Letters (A × Tag.Bits)} {v : Letters (A × Tag.Bits)}
      {σ B : ℝ} (Z : ℝ),
      let K := Tagged.Omit.channel ψ f R e freq g m z t
      let q := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n + h₀)
      Track l w K v p κ → ∀ hq : Track l w K v q κ,
      N₀+2 ≤ 2*J → 3 ≤ (N₀:ℝ) * (conjExponent (k:ℝ)-1) →
      0 < σ → σ ≤ 1 → C₀ ≤ B →
      ∀ᶠ x in Gain.sample l w m' Z, controls D p q (2*J) a σ (2*B) x →
        let y := price D p q x ^ σ
        ∃ T : ℕ, 0 < T ∧ (T:ℝ) ≤ C₀ * (1-log y) ∧
        ∃ s : ℕ → ℕ, ∃ h : ∀ N, N ≤ s N,
          (∀ N, N+16 ≤ s N) ∧
          (∀ N : ℕ, H * (1+(N:ℝ)+(1-log y)) ≤ s N) ∧
          (∀ N : ℕ, (s N:ℝ) ≤ C₀ * (H+3) * (1+(N:ℝ)+(1-log y))) ∧
        ∀ j : ℤ, (j.natAbs:ℝ) ≤ B * (1-log (price D p q x)) →
        ∀ f₁ f₂ : ℕ → ∀ r, Word (A × Tag.Bits) r → ℝ,
          Supplied ν η k d₀ D₀ T (shifted p x j) f₁ →
          Supplied ν η k d₀ D₀ T (shifted q x j) f₂ →
        ∀ (b' : ℕ) (U : ℝ), 0 ≤ U →
          Tested (K := K) Tagged.Omit.interior hκ (q := shifted q x j)
            (fun i => hq.floor x.1.1 (x.1.2.val+j+i)) (shifted p x j) f₁ f₂ k N₀ b' T y U s h →
          strong k (max b b') p q x.1.1 (x.1.2.val+j) ≤ U + C*y^(7/4:ℝ) := by
  obtain ⟨η₁,hη₁,hmove⟩ := Gain.Interior.moving.{u} hν
  obtain ⟨η₂,hη₂,hreduce⟩ := reduce hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro N₀
  obtain ⟨C₀,hC₀,h₀⟩ := hmove N₀
  refine ⟨C₀,hC₀,?_⟩
  intro κ hκ m k hk d₀ hd₀ D₀ hD₀
  obtain ⟨H₁,hH₁,h₁⟩ := h₀ κ m
  obtain ⟨H₂,_,h₂⟩ := hreduce N₀ C₀ hC₀ κ hκ m k hk d₀ hd₀ D₀ hD₀
  refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH J a hJ
  obtain ⟨C₁,hC₁,b₁,h₃⟩ := h₁ H ((le_max_left _ _).trans hH) J a
  obtain ⟨C₂,hC₂,b₂,h₄⟩ := h₂ H ((le_max_right _ _).trans hH) J a hJ
  refine ⟨C₁+C₂,by positivity,max b₁ b₂,?_⟩
  intro S A I _ _ _ _ X _ _ q₀ r ψ f R e ε d δ τ freq z t g hS h hψ l w
    u hε hm L n₀ hw hr hl ha m' hm' D p v σ B Z K q hp hq hN hN' hσ hσ' hB
  let _ : Nonempty A := (R 0).nonempty
  have hpq := price_scale hp hq hw D m' Z
  filter_upwards [hpq.pos,hpq.zero.eventually_le_const one_pos,
    Gain.Interior.along u hm L n₀ 0 hw hr hl ha hm' D Z (hC₀.trans_le hB) (2*J) a σ hp hq,
    h₃ u (hε.trans (min_le_left _ _)) hm L n₀ hw hr hl ha hm' D hκ Z hp hq hN hk
      (by omega) hN' hσ hσ' hB]
    with x hx hx' hinterval hmove hcontrol
  intro y
  obtain ⟨T,hT,hT',s,hs,hs₀,hs₁,hs₂,hall⟩ := hmove hcontrol
  refine ⟨T,hT,hT',s,hs,hs₀,hs₁,hs₂,?_⟩
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy₁ : y ≤ 1 := Real.rpow_le_one hx.le hx' hσ.le
  have hlog := Real.log_nonpos hx.le hx'
  have hy' : 1-log y ≤ 1-log (price D p q x) := by
    rw [show y = price D p q x ^ σ from rfl,Real.log_rpow hx]
    linarith only [mul_le_mul_of_nonpos_right hσ' hlog]
  have hT₀ : (T:ℝ) ≤ B * (1-log (price D p q x)) :=
    hT'.trans ((mul_le_mul_of_nonneg_left hy' hC₀.le).trans
      (mul_le_mul_of_nonneg_right hB (by linarith only [hlog])))
  intro j hj f₁ f₂ hf₁ hf₂ b' U hU htest
  have hI := hinterval hcontrol j hj T hT₀
  have hfee : 0 ≤ C₂*y^(7/4:ℝ) := by positivity
  have hfinal := hall j hj (max b₂ b') (U+C₂*y^(7/4:ℝ)) (add_nonneg hU hfee) (by
    intro N v hv hv'
    have he := h₄ hy hy₁ (hs N) (hs₁ N) (hs₂ N) hT' Tagged.Omit.interior hκ hI
      (hf₁.mono (min_le_right _ _)) (hf₂.mono (min_le_right _ _))
      (hε.trans (min_le_right _ _)) v hv hv'
    have ht := htest N v hv hv'
    have hw : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    refine (abs_sub_abs_le_abs_sub _ _).trans he |> sub_le_iff_le_add.mp |>.trans ?_
    calc
      _ ≤ C₂*(1+(N:ℝ))^b₂*y^(7/4:ℝ) + (1+(N:ℝ))^b'*U := add_le_add le_rfl ht
      _ = (1+(N:ℝ))^b₂*(C₂*y^(7/4:ℝ)) + (1+(N:ℝ))^b'*U := by ring
      _ ≤ (1+(N:ℝ))^(max b₂ b')*(C₂*y^(7/4:ℝ)) + (1+(N:ℝ))^(max b₂ b')*U :=
        add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (le_max_left _ _)) hfee)
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (le_max_right _ _)) hU)
      _ = _ := by ring)
  rw [max_assoc]
  exact hfinal.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
end
