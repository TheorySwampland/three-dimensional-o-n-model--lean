module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Marked

/-! Compute each normalized reading by carrying its unchanged full denominator to the parent, and charge only the selected coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

abbrev Reading := Finset (Finset Site) → ℂ

def total (H : ℝ) (S : Finset (Finset Site)) (f : Reading) :=
  ∑ D ∈ packets H S, f D

def value (H : ℝ) (S D : Finset (Finset Site)) (z f : Reading) :=
  total H D f / total H S z

variable {z f z' : Reading} {b : Finset (Finset Site) → Reading} {w : Finset Site → ℂ}

theorem packets_eq (hs : ∀ X ∈ S, Connected H X) :
    packets H S = (blocks (lattice H)).families S := by
  ext D
  rw [mem_packets,Gas.mem_families]
  constructor
  · rintro ⟨hd,hp⟩
    exact ⟨hd,fun X hX Y hY he => by
      by_contra hn
      exact he.elim hn (fun hh => hh ((apart_iff (hp.nonneg hX)).mpr (hp.apart _ hX _ hY hn)))⟩
  rintro ⟨hd,ha⟩
  refine ⟨hd,fun X hx => hs X (hd hx),fun X hX Y hY hn x hx y hy => ?_⟩
  exact lt_of_not_ge fun he => hn (ha _ hX _ hY (.inr fun h => h x hx y hy (.inr he)))

def Transfer (m : ℕ) (H : ℝ) (S P : Finset (Finset Site)) (z z' : Reading) :=
  ∀ T ∈ packets H P, ∑ c : Choice m H S T, z (assemble c) = z' T

def Branch (m : ℕ) (H : ℝ) (S D P : Finset (Finset Site)) (M : Finset Site)
    (f : Reading) (w : Finset Site → ℂ) (b : Finset (Finset Site) → Reading) :=
  ∀ V ∈ attached m H S M, V ∈ packets H D →
    ∀ T ∈ packets H (distant (lattice H) P (M ∪ output m V)),
      ∑ c : Choice m H S T, f (V ∪ assemble c) = (∏ X ∈ V, w X) * b V T

theorem Transfer.total_eq (hz : Transfer m H S P z z') (g : Geometry m H r u δ)
    (hi : Includes m H S P) (hp : ∀ X ∈ P, Connected H X) :
    total H S z = total H P z' := by
  rw [total,regroup_sum g hi,total,← packets_eq hp]
  exact sum_congr rfl hz

theorem Branch.split (hf : Branch m H S D P M f w b)
    (hz : Transfer m H S P z z') (g : Geometry m H r u δ)
    (hi : Includes m H S P) (hs : ∀ X ∈ S, Connected H X) (hp : ∀ X ∈ P, Connected H X)
    (hd : D ⊆ S) (he : available (lattice H) (title m) S M ⊆ D) :
    value H S D z f = ∑ V ∈ attached m H S M, (∏ X ∈ V, w X) *
      if V ∈ packets H D then value H P (distant (lattice H) P (M ∪ output m V)) z' (b V)
      else 0 := by
  rw [value,hz.total_eq g hi hp,total,marked g hs hi hd he,sum_div]
  refine sum_congr rfl fun V hv => ?_
  by_cases h : V ∈ packets H D
  · have hc : ∀ X ∈ distant (lattice H) P (M ∪ output m V), Connected H X :=
      fun X hx => hp _ (mem_filter.mp hx).1
    simp only [ite_eq_left h,value,total,← packets_eq hc,← mul_div_assoc,mul_sum]
    exact congrArg (· / _) (sum_congr rfl (hf V hv h))
  simp only [ite_eq_right h,zero_div,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
