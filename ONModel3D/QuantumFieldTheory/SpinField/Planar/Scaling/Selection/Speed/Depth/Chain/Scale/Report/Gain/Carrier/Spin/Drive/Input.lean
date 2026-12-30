module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Assemble the centered initial variation and all the local
increments into a single array of admissible inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Finset MeasureTheory Reference
open Selection.Meet (window depth PositiveScale)
open Selection.Meet.Reading (positive)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Feedback (summed)
open Tier (average Symmetric)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {β : Group3 →* Equiv.Perm A}

def Clips (m N n : ℕ) (S D ρ y : ℝ) : Prop :=
  ∀ i ≤ n, (width m:ℝ)^(3*(n+1))*(S*(Sweep.size D y i*
    (2*Sweep.size D y i/Sweep.entry y i)^N)) ≤ Sweep.entry y i*ρ^(n+1)

def Pays (m n : ℕ) (C B P : ℝ) : Prop :=
  ∀ j ≤ n, C*(j+1)*(width m:ℝ)^(3*j)*B ≤ P

def Inputs (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (q : ℕ → Letters A)
    (V : ℕ → ∀ r, Word A r → ℝ) (k N n : ℕ) (d b D B y : ℝ) : Prop :=
  ∀ (hh : ∀ i, Homogeneous (q i)) (hq : ∀ i S x, 0 < entries (q i) S x)
    (hs : ∀ i < n, K.push (q i) = q (i+1)),
    ∃ z : ℕ → ∀ r, Word A r → ℝ,
      (∀ i ≤ n, Admissible β (q i) ((N+1)*(2*(2*k))) d (Sweep.size D y i) (z i)) ∧
      Couple.Shifts (hh 0) (2*(2*k)) b B (summed (q 0) (V 0) - summed (q 0) (z 0)) ∧
      ∀ i (hi : i < n), Couple.Shifts (hh (i+1)) (2*(2*k)) b B
        (summed (q (i+1)) (V (i+1)) -
          (advance (hh i) (hq i) (hs i hi) (summed (q i) (V i)) + summed (q (i+1)) (z (i+1))))

theorem inputs {K : Channel (width m) A} {q : ℕ → Letters A}
    {V : ℕ → ∀ r, Word A r → ℝ} {k N n : ℕ} {d₀ d b D B y τ : ℝ}
    (h₀ : Start β (q 0) (V 0) ((N+1)*(2*k)) d₀ D)
    (h₁ : ∀ i < n, Step β K (q i) (q (i+1)) (V i) (V (i+1)) k ((N+1)*(2*k)) d τ b B)
    (ht : τ ≤ y^((15:ℝ)/8)) (hB : 0 ≤ B) :
    Inputs β K q V k N n (min d₀ d) (min d₀ b) D B y := by
  intro hh hq hs
  obtain ⟨z,hz,he⟩ := h₀ (hh 0)
  choose v hv hw using fun i hi => h₁ i hi (hh i) (hh (i+1)) (hq i) (hs i hi)
  let w (i : ℕ) : ∀ r, Word A r → ℝ :=
    Nat.casesOn i z (fun i => if h : i < n then v i h else 0)
  have hw' (i : ℕ) (hi : i < n) : w (i+1) = v i hi := by
    change (if h : i < n then v i h else 0) = _
    exact dite_eq_left hi
  refine ⟨w,?_,he.mono ?_ (min_le_left _ _) hB,?_⟩
  · rw [show (N+1)*(2*(2*k)) = 2*((N+1)*(2*k)) by ring]
    rintro (_|i) hi
    · exact ⟨hz.decays.mono le_rfl (min_le_left _ _) le_rfl,hz.carry,hz.mean⟩
    rw [hw' i (Nat.lt_of_succ_le hi)]
    have hu := hv i (Nat.lt_of_succ_le hi)
    exact ⟨hu.decays.mono le_rfl (min_le_right _ _) ht,hu.carry,hu.mean⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  intro i hi
  rw [hw' i hi]
  exact (hw i hi).mono le_rfl (min_le_right _ _) le_rfl

variable {l : Filter ℕ} {w : ℕ → ℝ} {p q : ℕ → ℤ → Letters A}
    {f g : ℕ → ℤ → ∀ r, Word A r → ℝ} {K : Channel (width m) A} {v : Letters A} {κ : ℝ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Source.inputs (u : Source β K l w p q f g) (hκ : 0 < κ) (hp : Track l w K v p κ)
    (hq : Track l w K v q κ) (hw : PositiveScale l w) (E : Detector A X) {m' : ℕ} (hm : 0 < m')
    (k N : ℕ) (hk : 1 ≤ k) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ D > (0:ℝ), ∃ a₀ J₀ : ℕ,
    ∀ R : ℕ, ∀ σ ∈ Set.Ioc (0:ℝ) (3/4), ∀ J ≥ J₀, ∀ B ≥ size R, ∀ a : ℕ, ∀ L : ℝ,
    ∀ᶠ s in Gain.sample l w m' L, controls E p q (2*J) a σ B s →
      let y := input E p q σ (w := w) (L := L)
      let t := depth y R s
      Inputs β K (line q s t) (line (contrast p q (family β f) (family β g)) s t)
        k N (3*t+1) d b D (y s^(-(a₀:ℝ))) (y s) := by
  let r := (N+1)*(2*k)
  have hr : 0 < r := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨d₀,hd₀,D,hD,hstart⟩ := u.start
    (fun n j => positive (hp.floor n j) hκ) (fun n j => positive (hq.floor n j) hκ) r hr
  obtain ⟨J₀,hJ₀,d,hd,b,hb,a₀,hstep⟩ := u.step k hk r hr
  refine ⟨min d₀ d,lt_min hd₀ hd,min d₀ b,lt_min hd₀ hb,D,hD,a₀,J₀,?_⟩
  intro R σ hσ J hJ B hB a L
  obtain ⟨C,hC,δ,hδ,hstep⟩ := hstep a
  have hprice := Gain.price_scale hp hq hw E m' L
  have hy : PositiveScale (Gain.sample l w m' L) (input E p q σ) := price_power hprice hσ.1
  filter_upwards [hstart.entire hw hm hprice hσ R,hstep.entire hw hm hprice hσ R,
    hy.pos,hy.zero.eventually_le_const hδ,control hprice hσ hB (2*J) a,
    Sweep.absorb hy (u := 15/8) (v := 31/16) (by norm_num) C]
    with s hstart hs hy hy' hu hsmall hc y t
  refine Drive.inputs (h₀ := hstart 0 (Nat.zero_le _)) ?_ hsmall (Real.rpow_nonneg hy.le _)
  intro i hi
  have hdist := (distance_lower (i := 2*J₀) (by omega) (show 2*J₀ ≤ 2*J by omega)).trans
    (hu hc i hi.le)
  unfold line
  rw [index_succ]
  exact hs i hi.le (y s) hy hy' hdist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
