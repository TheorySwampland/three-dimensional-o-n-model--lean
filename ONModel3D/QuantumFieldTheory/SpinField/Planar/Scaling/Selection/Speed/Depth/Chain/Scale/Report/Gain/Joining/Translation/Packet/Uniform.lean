module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Restriction

/-! On a single smaller disk the actual ratios are holomorphic and satisfy the sparse bounds and exponential coefficient rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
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

open Filter
variable {N N' e h : ℕ} {Z' : Tilt A} {T : ℕ → Tilt A}
    {d : Run m H N ℓ Z M f s B c} {d' : Run m H N' ℓ Z' M f s B c}

variable {K η : ℝ} [MeasurableSingletonClass A]

theorem Comparison.uniform (hc : Comparison m H T s)
    (g : Geometry m H r u δ) (hs : 0 < s) (hd : ∀ i, (T i).Disk η K) :
    ∃ a : ℝ, 0 < a ∧ a ≤ η ∧ a ≤ s ∧ Ledger T a ∧
      ∀ i, ∀ z ∈ ball (0:ℂ) a, (T i).partition z ≠ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc.nonzero
  obtain ⟨a,ha,hb,h⟩ := finite_disk hd N
  refine ⟨min a s,lt_min ha hs,(min_le_left ..).trans hb,min_le_right ..,
    restrict_ledger ((hc.charts g hs).ledger hs) (min_le_right ..),?_⟩
  intro i z hz
  rcases lt_or_ge i N with hi|hi
  · exact h i hi z (ball_subset_ball (min_le_left ..) hz)
  exact hN i hi z (ball_subset_ball (min_le_right ..) hz)

theorem Comparison.estimates (hc : Comparison m H T s)
    (g : Geometry m H r u δ) (hs : 0 < s) (hd : ∀ i, (T i).Disk η K) :
    ∃ a : ℝ, 0 < a ∧ a ≤ η ∧ a ≤ s ∧ Tube T a ∧ CauchyRate T := by
  obtain ⟨a,ha,hb,hs',h,hp⟩ := hc.uniform g hs hd
  have ht := h.tube hd ha hb hp
  exact ⟨a,ha,hb,hs',ht,h.rate ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
