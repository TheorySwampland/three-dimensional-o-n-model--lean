module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Domain

/-! Compute one finite comparison launch through any earlier cutoff. The cost of the top layer and every marked tower are paid by the same table. -/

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

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

variable {N : ℕ} {a : ℝ} {cost : Finset Site → ℝ}

variable {b q : ℂ → Reading} {L : History}

variable {σ η K : ℝ} {ω : ℕ → Finset Site → ℂ}

structure Measured (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (M : Finset Site) (f : Test A) (ω : ℕ → Finset Site → ℂ) (s C B c : ℝ) : Prop where
  positive : 0 ≤ H
  plain : Plain m H U N Z
  read : Reads Z.zone f
  charge : 0 ≤ c
  price : Prices m H U N ω s C
  small : 2*capacity H*C*s ≤ 1
  rate : exp 2 ≤ C
  budget : 2*capacity H*C*M.card ≤ B
  top : ∀ z ∈ ball (0:ℂ) s, ∃ cost : Finset Site → ℝ, (∀ X, 0 ≤ cost X) ∧
    (∑ X ∈ labels H U (N+1), exp (c*N)*cost X ≤ Real.log (3/2)) ∧
    plainBound m H U N Z z cost ∧
    ∀ W ∈ starts (grid Z.zone positive) (seedRegister m M) Z.zone,
      markedBound m H U (fixed ω) Z f W M positive N z B cost

variable {C : ℝ}

def Measured.run [MeasurableSingletonClass A] (h : Measured m H U N Z M f ω s C B c)
    (g : Geometry m H r u δ) (hl : ℓ ≤ N)
    (ha : ∀ z ∈ ball (0:ℂ) s, Smooth Z z) : Run m H N ℓ Z M f s B c := by
  choose cost hn hs hp hM using h.top
  have hL (z) (hz : z ∈ ball (0:ℂ) s) :
      ∑ X ∈ labels H U (N+1), exp (c*ℓ)*cost z hz X ≤ Real.log (3/2) :=
    le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) h.charge))
      (hn z hz X)) (hs z hz)
  refine ⟨h.positive,hl,C,h.small,h.rate,h.budget,h.read,U,fixed ω,
    family m H U (fixed ω) Z f,
    fun z hz => h.plain.tower g h.charge (hn z hz) (hL z hz) (hp z hz),
    fun _ _ => rfl,fun _ _ z hz => (ha z hz).regular, fun _ _ _ _ => rfl,?_⟩
  intro z hz W hW
  exact Tariff.first h.positive (h.price.tariff h.positive hz) (hM z hz W hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
