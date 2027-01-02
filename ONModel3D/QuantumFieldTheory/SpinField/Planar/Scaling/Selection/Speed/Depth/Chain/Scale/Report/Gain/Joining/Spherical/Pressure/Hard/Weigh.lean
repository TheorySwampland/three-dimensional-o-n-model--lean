module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip

/-! Evaluate each allowed order at the true pointwise density before
integrating. Only the real singleton mass of each cell occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow Filter MeasureTheory
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open QFTInfra.Foundation (Point Config)
open Pressure.Convolution (read lift project Symmetric inventory)
open Atlas (Cell Resolution embed embed_norm)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} (M : Model F) {n m : ℕ} {r A : ℝ}
    (c : Fin n → Fin 2) (x : Config 2 n)
    (s : Resolution) (l : ℕ) (e : Fin n → Cell (s.width l))

local notation "σ" => (1/(s.width l:ℝ))
local notation "τ" => (1/(m:ℝ))
local notation "y" => (legs c x (fun _ => tick M σ))

set_option maxHeartbeats 620000

open Pressure.Convolution.Raw (Priced)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
variable [Fintype κ] {o : F.Tables} {t : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C C' B Δ : ℝ} {p : Grade.Raw t book η C C' Δ}
    (u : Priced p M (Cell.center (n := m)) (1/(m:ℝ)) univ B)
    (h : Admissible M (1/(s.width l:ℝ)) p.δ) (f : SpinTest 2)
    (hT : Symmetric M (1/(m:ℝ)) u.table)

local notation "W" => Division.part (partition s l)
local notation "φ" => read M τ u.table hT
local notation "v" => lift M h.pos τ
local notation "Y" => fun i => Disk.channel ((W) (e i)) h f (c i)
local notation "F₁" => fun i x => Disk.amount ((W) (e i)) M p.δ f (c i) x •
  M.raw σ (one M σ (c i) x)

def singleWeight (x : Config 2 n) := ∏ i, localWeight s l (e i) (x i)

theorem singleWeight_le (x : Config 2 n) : |singleWeight s l e x| ≤ 1 := by
  rw [singleWeight,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ =>
    (abs_of_nonneg (local_nonneg ..)).le.trans (local_upper s l (e i) (x i))

theorem singleWeight_measurable : Measurable (singleWeight s l e) :=
  Finset.measurable_prod _ fun i _ =>
    (local_continuous s l (e i)).measurable.comp (measurable_pi_apply i)

theorem sample_one (hm : 0 < m) (hm' : m ≤ s.width l) (hM : 5 ≤ M.radius)
    (hA : 16 ≤ A) (he : Separated A e) (hf : Fit F) (hx : Function.Injective x) :
    (φ) (∏ i, (v) ((F₁) i (x i))) =
      singleWeight s l e x * Moment.density p.K (fun _ => f) c x := by
  rw [scalar_one M c x h.pos τ (fun i => Disk.amount ((W) (e i)) M p.δ f (c i) (x i)),
    map_smul,smul_eq_mul,Convolution.read_project]
  have hw : (∏ i, Disk.amount ((W) (e i)) M p.δ f (c i) (x i)) = singleWeight s l e x *
      ∏ i, source p.δ (tick M σ) f (c i) (x i) := prod_mul_distrib
  rw [hw,mul_assoc]
  by_cases h' : ∀ i, localWeight s l (e i) (x i) ≠ 0
  · have hg := supported M c x s l e hm hm' hM hA he h'
    rw [u.actual hg,mul_comm (∏ i, source _ _ _ _ _),
      read_source M c x (fun _ => tick M σ) p hf hg.2.1 (fun _ => ?_) hx f]
    exact (tick_upper M h.pos).trans (by linarith only [h.upper])
  push Not at h'
  obtain ⟨i,hi⟩ := h'
  rw [show singleWeight s l e x = 0 from prod_eq_zero (mem_univ i) hi,zero_mul,zero_mul]

theorem integrate_one (hm : 0 < m) (hm' : m ≤ s.width l) (hM : 5 ≤ M.radius)
    (hA : 16 ≤ A) (he : Separated A e) (hf : Fit F)
    (hi : Integrable (Moment.density p.K (fun _ => f) c)) :
    (φ) (∏ i, (v) ((Y) i)) =
      ∫ x, singleWeight s l e x * Moment.density p.K (fun _ => f) c x := by
  have hv (i) (t : N Graph → ℝ) (ht : Tested t) :
      t ((Y) i) = ∫ x, t ((F₁) i x) := by
    obtain ⟨L,hL⟩ := ht
    rw [hL,Disk.actual]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hL,map_smul,_root_.smul_apply,smul_eq_mul]
  have hi' : Integrable (fun x => singleWeight s l e x * Moment.density p.K (fun _ => f) c x) :=
    hi.norm.mono' ((singleWeight_measurable s l e).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (singleWeight_le s l e x))
  rw [← mul_one (∏ i, (v) ((Y) i))]
  refine rectangle M h.pos u.table hT (μ := fun _ : Fin n => (volume : Measure (Point 2)))
    (Y) (F₁) hv hi' 1 ?_
  filter_upwards [ae_injective_config n] with x hx
  rw [mul_one]
  exact sample_one M c x s l e u h f hT hm hm' hM hA he hf hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
