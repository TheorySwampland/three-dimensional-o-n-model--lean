module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Branch

/-! Real multiplicities are paid once. These complex weights apply to either field sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

open Draw (Atom atoms code label visible accepted)
variable {f₀ : Marked → ℂ} {a K : ℝ}

def unit (ω : Finset Site → ℂ) (i : Atom) := (i.1.card:ℂ)⁻¹ * ω i.1

theorem code_price (p : Marked) (ω : Finset Site → ℂ) :
    (∏ i ∈ Draw.code p, unit ω i) = (Draw.price p.1:ℂ) * ∏ X ∈ p.1, ω X := by
  rw [Draw.code,prod_image (Draw.tag_injective p).injOn,Draw.price_product]
  simp only [Complex.ofReal_prod,Complex.ofReal_inv,Complex.ofReal_natCast,← prod_mul_distrib]
  rfl

def pull (A : Finset Marked) (f : Marked → ℂ) (V : Finset Atom) :=
  if h : V ∈ A.image Draw.code then f (mem_image.mp h).choose else 0

theorem pull_code {A : Finset Marked} (hp : v₀ ∈ A) (f : Marked → ℂ) :
    pull A f (Draw.code v₀) = f v₀ := by
  have h := mem_image_of_mem Draw.code hp
  rw [pull,dite_eq_left h,Draw.code_injective (mem_image.mp h).choose_spec.2]

def collected (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site)
    (ω : Finset Site → ℂ) (f : Marked → ℂ) :=
  ∑ p ∈ branches m H S M, (Draw.price p.1:ℂ) * ((∏ X ∈ p.1, ω X) * f p)

theorem coded :
    collected m H S M ω f₀ =
      ∑ V ∈ Draw.accepted m H S M, (∏ i ∈ V, unit ω i) * pull (branches m H S M) f₀ V := by
  let A := branches m H S M
  have hi : A.image Draw.code ⊆ Draw.accepted m H S M := by
    intro V hV
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hV
    exact Draw.accepted_code (mem_filter.mp hp).1
  refine Eq.trans ?_ (sum_subset hi ?_)
  · rw [sum_image Draw.code_injective.injOn]
    refine sum_congr rfl fun p hp => ?_
    rw [code_price,pull_code hp,mul_assoc]
  intro V _ hn
  rw [pull,dite_eq_right hn,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
