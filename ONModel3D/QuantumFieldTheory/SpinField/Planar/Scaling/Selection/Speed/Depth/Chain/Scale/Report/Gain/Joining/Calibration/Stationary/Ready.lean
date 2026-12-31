module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Bound

/-! Choose the fraction of each nearest-site distance before
choosing the lattice. The same threshold works for every channel
with the prescribed Fourier bound and support margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Report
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

theorem attracting_ready (R : Replacement F u Δ σ) (η : Wide) (mark : Fin 2 → A → ℝ)
    (T : Trial (R.scalar mark R.base) a) (hr : 0 < r) (ha : r < a)
    {P : Y →L[ℝ] Y} (hP : ‖P‖ ≤ 1)
    (hA : 1 ≤ F.protect) (hu₀ : 0 < u) (hu : u < 1/2) (hq₀ : 0 ≤ q)
    (hq : q < u) (hB : u ≤ B) (hC : 0 < C)
    (hΔ : 0 ≤ Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2) (hη : Placement.loss F η.val ≤ σ) :
    ∃ H ≥ (1:ℝ), ∀ᶠ m : ℕ in atTop, (∃ l : ℤ, (width m:ℝ) = F.period^l) →
      ∀ K : Reference.Channel (width m) A, Meet.Mixing.Interior K → Expansion K mark Δ C q →
      ∃ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
        S.η = η ∧ S.mark = mark ∧ S.r = q ∧ S.clearance = B ∧
        S.op = R ∧ S.weights.Realizes K mark q ∧
        (Interval.Estimate a r
          (fun s => R.scalar mark R.base (S.action P R.base (T.line s))) →
          ∃ U, S.Branch P T.base U ∧ ‖U R.base‖ ≤ H ∧
            a-r ≤ |R.scalar mark R.base (U R.base)| ∧ Attracts S P T.base U) := by
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := fraction hu hq (hu₀.trans_le hB)
  obtain ⟨D,hD⟩ := R.uniform mark
  let α := Δ+3*σ
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ width n by unfold id width; omega) tendsto_id
  have hv : Tendsto (fun n => (width n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hw)
  obtain ⟨H,hH,hf⟩ := uniform_attracting (Δ := Δ) (ceiling F A η c C D α) hσ hP hr ha T D α
  refine ⟨H,hH,?_⟩
  filter_upwards [hf,hv.eventually (gt_mem_nhds hc)] with m hm hmc hl K hi he
  obtain ⟨Θ,_,w,hw⟩ := fourier hi hq₀ hC he
  let G : Grading F m :=
    ⟨hl,one_lt_pow₀ F.period_gt F.long_pos,c,h₁,hmc.le⟩
  let S : Step F u Δ σ m A Θ :=
    ⟨η,mark,q,B,C,hC,hA,G,⟨hu₀.le,hu,hB,h₂,h₃⟩,w,R⟩
  exact ⟨Θ,inferInstance,S,rfl,rfl,rfl,rfl,rfl,hw,hm Θ inferInstance S
    (S.estimate hD hΔ hσ.le hs hη) (fun _ => rfl) rfl⟩

theorem ready (R : Replacement F u Δ σ) (η : Wide) (mark : Fin 2 → A → ℝ)
    (T : Trial (R.scalar mark R.base) a) (hr : 0 < r) (ha : r < a)
    {P : Y →L[ℝ] Y} (hP : ‖P‖ ≤ 1)
    (hA : 1 ≤ F.protect) (hu₀ : 0 < u) (hu : u < 1/2) (hq₀ : 0 ≤ q)
    (hq : q < u) (hB : u ≤ B) (hC : 0 < C)
    (hΔ : 0 ≤ Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2) (hη : Placement.loss F η.val ≤ σ) :
    ∃ H ≥ (1:ℝ), ∀ᶠ m : ℕ in atTop, (∃ l : ℤ, (width m:ℝ) = F.period^l) →
      ∀ K : Reference.Channel (width m) A, Meet.Mixing.Interior K → Expansion K mark Δ C q →
      ∃ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
        S.η = η ∧ S.mark = mark ∧ S.r = q ∧ S.clearance = B ∧
        S.op = R ∧ S.weights.Realizes K mark q ∧
        (Interval.Estimate a r
          (fun s => R.scalar mark R.base (S.action P R.base (T.line s))) →
          ∃ U, S.Branch P T.base U ∧ ‖U R.base‖ ≤ H ∧
            a-r ≤ |R.scalar mark R.base (U R.base)|) := by
  obtain ⟨H,hH,h⟩ := attracting_ready R η mark T hr ha hP hA hu₀ hu hq₀ hq hB hC hΔ hσ hs hη
  refine ⟨H,hH,?_⟩
  filter_upwards [h] with m hm hl K hi he
  obtain ⟨Θ,inst,S,h₁,h₂,h₃,h₄,h₅,h₆,hh⟩ := hm hl K hi he
  refine ⟨Θ,inst,S,h₁,h₂,h₃,h₄,h₅,h₆,fun ht => ?_⟩
  obtain ⟨U,hU,hu,hlow,_⟩ := hh ht
  exact ⟨U,hU,hu,hlow⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
