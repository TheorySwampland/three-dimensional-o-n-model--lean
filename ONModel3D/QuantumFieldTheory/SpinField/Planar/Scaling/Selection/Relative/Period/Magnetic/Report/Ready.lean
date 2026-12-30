module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the fraction of each nearest-site distance before
choosing the lattice. The same threshold works for every channel
with the prescribed Fourier bound and support margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)
open Filter Speed.Depth.Chain.Lookup.Symmetry
open scoped Topology

variable {a r C B q : ℝ}

theorem fraction (hu : u < 1/2) (hq : q < u) (hB : 0 < B) :
    ∃ c > (0:ℝ), c ≤ 1 ∧ B*c + u ≤ 1 ∧ q+B*c ≤ u := by
  have ha : 0 < 1-u := by linarith
  have hb := sub_pos.mpr hq
  let c := min 1 (min ((1-u)/B) ((u-q)/B))
  have he : 0 < c := by unfold c; positivity
  have hn : c ≤ min ((1-u)/B) ((u-q)/B) := min_le_right _ _
  refine ⟨c,he,min_le_left _ _,?_,?_⟩
  · have h := (le_div_iff₀ hB).mp (hn.trans (min_le_left _ _))
    rw [mul_comm] at h
    exact le_sub_iff_add_le.mp h
  have h := (le_div_iff₀ hB).mp (hn.trans (min_le_right _ _))
  rw [mul_comm] at h
  exact le_sub_iff_add_le'.mp h

def ceiling (F : Frame κ) (A : Type) [Fintype A] (η : Wide) (c C D α M : ℝ) :=
  let K := C * D * M * (c/F.ratio.val)^(-α)
  let H := (Fintype.card (Mode A) : ℝ) * (Fintype.card Bool * (2*K))
  C * Real.exp η.val * Packing.budget (H * Packing.rate 27 α) α

theorem ready (R : Replacement F u Δ σ) (η : Wide) (mark : Fin 2 → A → ℝ)
    (T : Trial (R.scalar mark R.base) a) (hr : 0 < r)
    {P : Y →L[ℝ] Y} (hP : ‖P‖ ≤ 1)
    (hA : 1 ≤ F.protect) (hu₀ : 0 < u) (hu : u < 1/2) (hq₀ : 0 ≤ q)
    (hq : q < u) (hB : u ≤ B) (hC : 0 < C)
    (hΔ : 0 ≤ Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2) (hη : Placement.loss F η.val ≤ σ) :
    ∀ᶠ m : ℕ in atTop, (∃ l : ℤ, (width m:ℝ) = F.period^l) →
      ∀ K : Reference.Channel (width m) A, Meet.Mixing.Interior K → Expansion K mark Δ C q →
      ∃ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
        S.η = η ∧ S.mark = mark ∧ S.r = q ∧ S.clearance = B ∧
        S.op = R ∧ S.weights.Realizes K mark q ∧
        (Interval.Estimate a r
          (fun s => R.scalar mark R.base (S.action P R.base (T.line s))) →
          ∃ U, S.Branch P T.base U) := by
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := fraction hu hq (hu₀.trans_le hB)
  obtain ⟨D,hD⟩ := R.uniform mark
  let α := Δ+3*σ
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ width n by unfold id width; omega) tendsto_id
  have hv : Tendsto (fun n => (width n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hw)
  have hf := Step.large (Δ := Δ) (ceiling F A η c C D α) hσ hP hr T D α
  filter_upwards [hf,hv.eventually (gt_mem_nhds hc)] with m hm hmc hl K hi he
  obtain ⟨Θ,_,w,hw⟩ := fourier hi hq₀ hC he
  let G : Grading F m :=
    ⟨hl,one_lt_pow₀ F.period_gt F.long_pos,c,h₁,hmc.le⟩
  let S : Step F u Δ σ m A Θ :=
    ⟨η,mark,q,B,C,hC,hA,G,⟨hu₀.le,hu,hB,h₂,h₃⟩,w,R⟩
  exact ⟨Θ,inferInstance,S,rfl,rfl,rfl,rfl,rfl,hw,hm Θ inferInstance S
    (S.estimate hD hΔ hσ.le hs hη) (fun _ => rfl) rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
