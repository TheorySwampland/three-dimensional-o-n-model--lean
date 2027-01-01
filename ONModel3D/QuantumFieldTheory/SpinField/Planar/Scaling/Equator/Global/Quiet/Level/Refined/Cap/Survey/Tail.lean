module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A linear increase in resolution achieves any requested geometric accuracy on the parameter interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s

local notation "E₁" => ball c b
local notation "T₁" => ring c i o

open Refined.Dyadic (step)
open Refined.Section (charge)
open Refined.Boundary (multiplier multiplier_pos)
variable {N S L : Set ℂ} {p : ℂ} {A R r : ℝ} {n : ℕ} {Y : H →L[ℂ] H}
variable {U : Set ℝ} {Z : ℝ → H} {ε γ : ℝ}

open Cap.Reservoir (Schedule tail Sample)
open Real

def cost (A γ t : ℝ) (n : ℕ) := Dyadic.cost A γ (step t (n+1))

theorem geometric (ht : 0 < t) :
    tail C t n (cost A γ t) = tail C t 0 (cost A γ t) * ((1/2:ℝ)^γ)^n := by
  have hu : (0:ℝ) ≤ 1/2 := by norm_num
  have hh (i : ℕ) : cost A γ t i / min (step t i) (step t (i+1)) =
      A*(t/2)^γ*((1/2:ℝ)^γ)^i := by
    have hi : step t (i+1) ≤ step t i := by rw [Dyadic.half]; linarith only [Dyadic.pos ht i]
    have hd : step t (i+1) = (t/2)*(1/2)^i := by
      rw [step,pow_succ,div_pow,one_pow]
      field_simp
    rw [cost,Dyadic.cost,min_eq_right hi,mul_div_cancel_right₀ _ (Dyadic.pos ht _).ne',
      hd,mul_rpow (by positivity) (by positivity),← rpow_natCast_mul hu,mul_comm (i:ℝ),
      rpow_mul_natCast hu,mul_assoc]
  unfold tail
  rw [← tsum_mul_right]
  exact tsum_congr fun k => by rw [hh,hh,add_zero,pow_add]; ring

theorem accuracy (ht : 0 < t) (hγ : 0 < γ) (hε : 0 < ε) (C A : ℝ) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ n in atTop, tail C t (l*n) (cost A γ t) ≤ ε^n := by
  let q := (1/2:ℝ)^γ
  have hp : 0 < q := by unfold q; positivity
  have hq : q < 1 := rpow_lt_one (by norm_num) (by norm_num) hγ
  obtain ⟨l,hl,h⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq).eventually_lt_const hε)).exists
  refine ⟨l,hl,?_⟩
  let D := tail C t 0 (cost A γ t)
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (pow_nonneg hp.le l) hε.le) ((div_lt_one hε).mpr h)).const_mul D
  filter_upwards [hh.eventually_le_const (by simp : D*0 < 1)] with n hn
  rw [geometric ht,pow_mul,← div_le_one (pow_pos hε _),mul_div_assoc,← div_pow]
  exact hn

variable [TopologicalSpace.SeparableSpace H]

theorem schedules (m : State G y s) (hr : Read.Dyadic.Regional G)
    (ht : 0 < t) (hk : u ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u t E)
    (h : Window.Room W T B) (hd : Uniform W G.vacuum Z U)
    (hp : ∀ z ∈ U, ‖Z z‖ = 1 ∧ ∃ D, 0 ≤ D ∧ Prepares B G.vacuum (Z z) D) :
    ∃ A γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ z ∈ U,
      Schedule W (Z z) G.vacuum u t E T n (cost A γ t) 1 := by
  obtain ⟨K,hK,he⟩ := ha
  obtain ⟨R,hR,h₁⟩ := Dyadic.bounded K
  obtain ⟨D,γ,hD,hγ,hh⟩ := hd.common (K.card+36) hR
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((he.and (hu.eventually hh)).and (hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))).and (Reservoir.room h ht))
  refine ⟨D,γ,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  obtain ⟨hx,L,hL,hp⟩ := hp z hz
  have hw : Stream B G.vacuum (fun _ => Z z) (Z z) L :=
    ⟨hx,fun _ => hx,hL,tendsto_const_nhds,hp,fun _ => hp⟩
  refine ⟨Dyadic.summable ht hγ D,?_,?_⟩
  · intro l hl p hp A B L hg
    exact (Passage.scaled m.net m.circles hr m.scale hg (div_pos (Dyadic.pos ht _) (by norm_num))
      (hw.mono ((hN _ (hn.trans hl)).2 _ hp))).finite
  intro l hl
  obtain ⟨⟨⟨h₂,h₃⟩,h₄⟩,_⟩ := hN l (hn.trans hl)
  have hs := Dyadic.pos ht (l+1)
  have hi : step t l = 2*step t (l+1) := by rw [Dyadic.half]; ring
  rw [hi,one_mul,cost]
  refine ⟨le_rfl,by linarith only [hs],by unfold Dyadic.cost; positivity,?_⟩
  exact fun _ _ _ hcut _ => h₃ _ _ _ (Dyadic.small hK hk h₂ hs (le_of_lt h₄) hR h₁ hcut) z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
