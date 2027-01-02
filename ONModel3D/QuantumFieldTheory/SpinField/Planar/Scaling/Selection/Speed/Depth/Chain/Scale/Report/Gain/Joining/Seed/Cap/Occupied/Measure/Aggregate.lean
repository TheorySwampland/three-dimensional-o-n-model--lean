module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Hold

/-! The single-site identity persists after averaging the two retained measures. Each exterior uses its own support and appears only once in the common reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure

open Finset Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure
open Spherical.Pressure.Convolution (project lift Localized)
open Spherical.Atlas (Cell)
open QFTInfra.Foundation (Point)
open Lens (View)
open Observe (Admitted Fixed vertex vertex_mul)
open Grid.Reading (near Far)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {s q U B ζ : ℝ} {hζ : 0 < ζ}
    {c : Point 2} {r : ℝ} {v : View F c r} {J O : Graph}
    {b n : ℕ} {i : Cell (n*b)} {y z : N Graph} {S t : Finset (Cell (n*b))}
    {o : F.Tables} {l : Grade.Gain F o} {book : Book κ} {η : Wide}
    {C A Δ : ℝ} {p : Grade.Raw l book η C A Δ} (d : Fixed p v M J s q U B ζ hζ)
    {a e : Convolution.Space M s}

local notation "P₀" => d.table.pair

set_option maxHeartbeats 1000000 in
theorem aggregate_left (hf : Fit F) (hu : 0 < U) (h : Matches M p i y z)
    (hn : 0 < n) (hb : 4 ≤ b) (h₀ : 0 < 1/((n*b:ℕ):ℝ)) (h₁ : 0 < 1/(n:ℝ))
    (hS : Room v M U true J n S) (hi : i ∈ S)
    (ha : Localized M s (Hold v M U true J n S) a) (he : Localized M s (Admitted v M U false J) e)
    (ht : t ⊆ S) (hO : Grid.Reading.near M n t O) (hd : Grid.Reading.Far M n i t) :
    (P₀) (a * (lift M h₀ s y * vertex M s O)) e =
      (P₀) (a * (lift M h₁ s z * vertex M s O)) e := by
  rw [mul_comm a, mul_comm a]
  refine d.table.compare_first ha he _ _ ?_
  intro g hg u hu'
  have h₃ := hg.add hS hi ht hO hd
  change (P₀) (lift M h₀ s y * vertex M s O * vertex M s g) (vertex M s u) =
    (P₀) (lift M h₁ s z * vertex M s O * vertex M s g) (vertex M s u)
  rw [mul_assoc (lift M h₀ s y),mul_assoc (lift M h₁ s z),vertex_mul]
  exact left d hf hu h hn hb h₀ h₁ (hS.free hi) h₃.1 hu' h₃.2

set_option maxHeartbeats 1000000 in
theorem aggregate_right (hf : Fit F) (hu : 0 < U) (h : Matches M p i y z)
    (hn : 0 < n) (hb : 4 ≤ b) (h₀ : 0 < 1/((n*b:ℕ):ℝ)) (h₁ : 0 < 1/(n:ℝ))
    (hS : Room v M U false J n S) (hi : i ∈ S)
    (ha : Localized M s (Admitted v M U true J) a) (he : Localized M s (Hold v M U false J n S) e)
    (ht : t ⊆ S) (hO : Grid.Reading.near M n t O) (hd : Grid.Reading.Far M n i t) :
    (P₀) a (e * (lift M h₀ s y * vertex M s O)) =
      (P₀) a (e * (lift M h₁ s z * vertex M s O)) := by
  rw [mul_comm e, mul_comm e]
  refine d.table.compare_second ha he _ _ ?_
  intro g hg u hu'
  have h₃ := hu'.add hS hi ht hO hd
  change (P₀) (vertex M s g) (lift M h₀ s y * vertex M s O * vertex M s u) =
    (P₀) (vertex M s g) (lift M h₁ s z * vertex M s O * vertex M s u)
  rw [mul_assoc (lift M h₀ s y),mul_assoc (lift M h₁ s z),vertex_mul]
  exact right d hf hu h hn hb h₀ h₁ (hS.free hi) hg h₃.1 h₃.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
