module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Scales
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Remote

/-! The two local comparisons have the same magnetic prefactor.
Cancel it before choosing the ratio of the radii. Only the final
loss constant depends on the upper bound for that ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile tile_subset tile_card tile_size)
open Diagonal (Local)
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Arrival (place)

def relative (β : ℝ) (r : ℕ) :=
  amplitude (XY.freeState β) r / level β r ^ 2

structure Price where
  e : ℝ
  K : ℝ
  U : ℝ
  A : ℝ
  weight : 0 < e
  base : 1 ≤ K
  time : 0 < U
  anchor : 0 < A

variable {ξ : ℝ} {R t M L s : ℕ} {β : Band} {z : Site}

def Price.threshold (p : Price) (ξ : ℝ) := tolerance p.K p.K p.A p.e⁻¹ ξ

theorem Price.threshold_pos (p : Price) (hξ : 0 < ξ) : 0 < p.threshold ξ :=
  tolerance_pos p.base p.base p.anchor (inv_pos.mpr p.weight) hξ

def Price.loss (p : Price) (M : ℕ) := constant p.K p.U M

theorem Price.loss_pos (p : Price) (hM : 1 ≤ M) : 0 < p.loss M :=
  constant_pos p.base p.time hM

structure Pair (p : Price) (β : Band) (ξ : ℝ) (M R t : ℕ) : Prop where
  positive : 1 ≤ R
  separated : 12*R ≤ t
  divides : R ∣ t
  size : t ≤ M*R
  drop : relative β t ≤ p.threshold ξ * relative β R

variable {p : Price}

theorem Pair.outer (a : Pair p β ξ M R t) : 1 ≤ t :=
  a.positive.trans ((show R ≤ 12*R by omega).trans a.separated)

theorem Pair.inner (a : Pair p β ξ M R t) : 0 < p.e * level β R ^ 2 :=
  mul_pos p.weight (sq_pos_of_pos (Weak.level_pos (in_band β.property) a.positive))

theorem Pair.large (a : Pair p β ξ M R t) : 0 < p.e * level β t ^ 2 :=
  mul_pos p.weight (sq_pos_of_pos (Weak.level_pos (in_band β.property) a.outer))

def Pair.scales (a : Pair p β ξ M R t) : Scales β ξ t where
  r := R
  M := M
  K := p.K
  k := p.K
  U := p.U
  e := p.e⁻¹
  A := p.A
  m := p.e * level β t ^ 2
  b := amplitude (XY.freeState β) t
  g := p.e * level β R ^ 2
  f := amplitude (XY.freeState β) R
  near := a.positive
  spaced := a.separated
  divides := a.divides
  size := a.size
  one := p.base
  inner := p.base
  time := p.time
  price := inv_pos.mpr p.weight
  pole := p.anchor
  outer_pos := a.large
  inner_pos := a.inner
  charge := (Return.Active.band β).amplitude_pos _
  density := by rw [inv_mul_cancel_left₀ p.weight.ne']
  drop := by
    rw [mul_comm p.e, mul_comm p.e, ← div_div, ← div_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right a.drop p.weight.le

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}

def Timed (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (β : ℝ) (z : Site) (t : ℕ) (e U : ℝ) : Prop :=
  ∀ y v : I,
    let D := tile t z
    let b := amplitude (XY.freeState β) t
    second G q D P y v ≤ U * D.card * b *
      (diagonal G q D P y v + b / ((D.card:ℝ) * (e * level β t ^ 2)) * pairs G q D P y v)

theorem Timed.adjust {U V e : ℝ} (h : Timed G q P β z t 1 U)
    (he : 0 < e) (hU : U ≤ V) (hV : U * e ≤ V) :
    Timed G q P β z t e V := by
  intro y v D b
  have hb : 0 < b := (Return.Active.band β).amplitude_pos t
  have hd : 0 ≤ diagonal G q D P y v :=
    Finset.sum_nonneg fun _ _ => Arrival.four_nonneg ..
  have hp : 0 ≤ pairs G q D P y v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Arrival.four_nonneg ..
  have hs : b / ((D.card:ℝ) * level β t ^ 2) =
      e * (b / ((D.card:ℝ) * (e * level β t ^ 2))) := by
    rw [mul_comm e (level β t ^ 2), ← mul_assoc (D.card:ℝ),
      ← div_div b ((D.card:ℝ) * level β t ^ 2) e, mul_div_cancel₀ _ he.ne']
  refine (h y v).trans ?_
  change U * D.card * b * (diagonal G q D P y v +
    b / ((D.card:ℝ) * (1 * level β t ^ 2)) * pairs G q D P y v) ≤ _
  rw [one_mul,hs]
  have h₁ := mul_le_mul_of_nonneg_right hU
    (by positivity : 0 ≤ D.card * b * diagonal G q D P y v)
  have h₂ := mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ D.card * b *
    (b / ((D.card:ℝ) * (e * level β t ^ 2))) * pairs G q D P y v)
  linarith only [h₁,h₂]

theorem Pair.data (a : Pair p β ξ M R t)
    (hl : Local G q (tile t z) P (tile (2*t) z) p.K (p.e * level β t ^ 2)
      (amplitude (XY.freeState β) t))
    (hs : ∀ c, tile R c ⊆ tile t z → Local G q (tile R c) P (tile (2*R) c)
      p.K (p.e * level β R ^ 2) (amplitude (XY.freeState β) R))
    (ht : Timed G q P β z t p.e p.U)
    (y : I) (s L : ℕ) :
    a.scales.Data G q P z y s L :=
  ⟨⟨_,hl⟩,fun c hc => ⟨_,hs c hc⟩,fun v _ _ _ => ht y (P v)⟩

theorem enlarge {A : ℝ} (hA : A ≤ p.A)
    (ha : Anchor G q P β A (amplitude (XY.freeState β) t) s t L) :
    Anchor G q P β p.A (amplitude (XY.freeState β) t) s t L := by
  intro z hz v hv hD x hx w hw hgap
  exact (ha z hz v hv hD x hx w hw hgap).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA ((Return.Active.band β).amplitude_pos _).le)
    (Jump.guide_pos (in_band β.property) z v).le)

theorem volume {r : ℕ} (hr : 1 ≤ r) (z : Site) : (r:ℝ)^3 ≤ (tile r z).card := by
  rw [tile_card]
  exact (tile_size hr).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
