module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Point

/-! Normalize the detector increment and align all the time
coordinates with the previously chosen physical jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Residual (view atOffset unitScale unit_positive unit_length unit_power remap)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}

variable (h : Linked l w n K v κ D P (layers Z))
    (i : Position l (size D P (layers Z) w n))

local notation "α" => size D P (layers Z) w n
local notation "y" => unitScale (size D P (layers Z) w n)
local notation "j" => fun s => move (i.val s) s

open Residual (slot slice)

include h in
omit [Nonempty A] in
theorem direction (hc' : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w) :
    ∃ x : ℕ → X, Placement.Point l g y R j (view i.val P) (view i.val (layers Z))
      (fun s => chain Z (a s)) D x := by
  have hy := unit_positive h.positive
  have ht := unit_length h.positive h.length
  have hj : Tendsto j l g := hc'.shift hl hw ht (remap h.positive i)
  have hr : window y =o[l] fun s => (R (move (i.val s) s):ℝ) :=
    hc'.shifted_room hl hw ht (remap h.positive i)
  refine ⟨fun s => (y s^8)⁻¹ • gap D P (layers Z) s (i.val s),hy,hj,hr,?_,?_,?_⟩
  · obtain ⟨B,hB,hb⟩ := i.size
    filter_upwards [Residual.detector h (by positivity : 0 < B+1) (by norm_num : ((8:ℕ):ℝ)/64 < 1),
      hb,h.positive.pos,hy.pos,h.positive.large] with s hd hb hp hz hs
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hz 8)),
      inv_mul_le_iff₀ (pow_pos hz 8),mul_one,unit_power hp]
    exact hd _ (hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hs)))
  · filter_upwards [hy.pos] with s hs
    rw [smul_inv_smul₀ (pow_pos hs 8).ne']
    simp only [view,atOffset,add_zero,gap]
  intro B _
  filter_upwards [Residual.inside hy hr B,(Residual.time_limit l y B).eventually
    (hj.eventually hc'.positions)] with s hi hp
  have he := hi.eq
  change a (move (i.val s.1) s.1) + (R (move (i.val s.1) s.1)+1) = move (i.val s.1) s.1 at hp
  have hp' : (move (i.val s.1) s.1 : ℤ) = (s.1:ℤ) + i.val s.1 := by
    have hm : 0 < move (i.val s.1) s.1 := by omega
    unfold move at hm ⊢
    omega
  change Z (((s.1:ℤ)+(i.val s.1+s.2)).toNat) =
    Z (a (move (i.val s.1) s.1)+(slot R j s+1))
  apply congrArg Z
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
