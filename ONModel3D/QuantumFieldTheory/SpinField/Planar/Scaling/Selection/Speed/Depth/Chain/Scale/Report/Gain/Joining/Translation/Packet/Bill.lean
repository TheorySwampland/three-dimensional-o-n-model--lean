module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Launchable

/-! Attach the actual scalar factors, keeping only the powers of the parameter outside each normalized terminal reading. -/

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

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}


abbrev Payments := ℕ → ℂ → Finset Site → ℂ
abbrev Record := History → ℂ → Reading

def follow (F : Record) (V : Finset (Finset Site)) : Record := fun L => F (V :: L)

def bill (w : Payments) (F : Record) (j : ℕ) : Leaf
  | [] => fun z => F [] z ∅
  | V :: L => fun z => scale (w j z) V * bill w (follow F V) (j+1) L z

theorem series_congr {f g : Leaf} (he : ∀ L, f L t = g L t) :
    series m H U j M D f n t = series m H U j M D g n t := by
  induction n generalizing j M D f g with
  | zero => exact he []
  | succ n ih =>
    rw [series,series,Finset.sum_apply,Finset.sum_apply]
    refine sum_congr rfl fun V _ => ?_
    rw [Pi.mul_apply,Pi.mul_apply,ih (f := push f V) (g := push g V) (fun L => he (V :: L))]

theorem series_bill (w : Payments) (F : Record) :
    series m H U (j+1) M D (push (bill w F j) V) n t =
      scale (w j t) V * series m H U (j+1) M D (bill w (follow F V) (j+1)) n t := by
  rw [← series_scale]
  exact series_congr fun L => by rw [push,bill]

theorem Branch.empty {f : Reading} {w : Finset Site → ℂ} {b : Finset (Finset Site) → Reading}
    (hf : Branch m H S D P M f w b) : b ∅ ∅ = f ∅ := by
  have he := hf ∅ (mem_active.mp (empty_active m H S D M 0)).1 (empty_packet H D)
    ∅ (empty_packet H _)
  let z : Choice m H S ∅ := fun i => (notMem_empty _ i.property).elim
  have hu (i : Choice m H S ∅) : i = z := funext fun a => (notMem_empty _ a.property).elim
  have ha : assemble z = ∅ := by
    ext
    simp only [mem_assemble,notMem_empty,iff_false]
    rintro ⟨i,_⟩
    exact notMem_empty _ i.property
  rw [sum_eq_single_of_mem z (mem_univ _) (fun i _ h => (h (hu i)).elim),ha,empty_union,
    prod_empty,one_mul] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
