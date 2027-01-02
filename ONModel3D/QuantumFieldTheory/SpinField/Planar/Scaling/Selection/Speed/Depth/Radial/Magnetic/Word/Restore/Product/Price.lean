module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Shell

/-! Spend the outermost visit of each string at full price. All remaining annuli are concentric at the actual insertion, independently of the choice of mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (mix portions)
open Meet.Calibration (normalized)
open SiteData (point unit)
open Real
variable {I : Type} {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2}
    {r₀ : Spacing} {D₀ u : I → ℝ} {ℓ B : ℝ}

open Chain.Scale.Report.Gain.Joining

variable {η ρ : ℝ} {p : I → Spot} {d : I → ℕ}

open Shield.Raw.Gate (recover)
open Noise (fine mapped)
open Division (Restores Moments)

variable [Nonempty (A × Tag.Bits)] [MeasurableSpace (A × Tag.Bits)]
    [MeasurableSingletonClass (A × Tag.Bits)] {q : Letters (A × Tag.Bits)}

def bill [Fintype I] (p : I → Spot) := expense (fun i => (p i).y) (fun i => (p i).R)

def annuli (p : I → Spot) (t : ℝ) (d : I → ℕ) (k : Position d) :=
  strip (p k.1).x ((p k.1).size t (k.2.val+1))

def Paid {A : Type} [MeasurableSpace A] (q : Letters A) (t η ρ D : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Spot), Wide p →
    ∀ d : I → ℕ, ∃ᶠ n in atTop, Shield.Raw.Gate.Finite q n
      (annuli p t d) η (exp (D * bill p) * ρ ^ (∑ i, d i))

def innerCount (d : I → ℕ) (i : I) := d i - 1

variable [Fintype I]

omit [Nonempty (A × Tag.Bits)] [MeasurableSpace (A × Tag.Bits)]
  [MeasurableSingletonClass (A × Tag.Bits)] in
theorem omit_first (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ t b : ℝ) (p : I → Spot) (d : I → ℕ) :
    (∫ ω, portions (events μ V δ t b p) d ω ∂μ.toMeasure) ≤
      ∫ ω, portions (fun i j => events μ V δ t b p i (j+1)) (innerCount d) ω ∂μ.toMeasure := by
  have hc (r : I → ℕ) (f : ℕ → ℕ) : Capped μ.toMeasure
      (portions (fun i j => events μ V δ t b p i (f j)) r) :=
    Capped.product (S := univ) fun i _ => Capped.product (S := range (r i)) fun j _ =>
      ((p i).capped μ V δ t (f j)).flagged b
  refine integral_mono (hc d id).integrable (hc (innerCount d) (· + 1)).integrable fun ω => ?_
  refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => flag_nonneg ..) fun i _ => ?_
  unfold innerCount
  cases d i with
  | zero => simp
  | succ n =>
    rw [prod_range_succ',Nat.succ_sub_one]
    exact mul_le_of_le_one_right (prod_nonneg fun j _ => flag_nonneg ..)
      (by unfold events flag; split <;> simp)

theorem removed_le (d : I → ℕ) :
    (∑ i, d i) ≤ (∑ i, innerCount d i) + Fintype.card I := by
  simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (f := d) (g := fun i => innerCount d i + 1)
      (fun i _ => by unfold innerCount; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
