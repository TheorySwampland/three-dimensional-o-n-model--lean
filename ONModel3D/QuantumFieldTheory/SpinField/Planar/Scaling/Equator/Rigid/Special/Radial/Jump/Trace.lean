module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Row
import Mathlib.Tactic.Linarith

/-! On one side of the plane, varying the times of the other letters does not affect the trace at the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {n m : ℕ} {Q : FieldLaw 2} {L : Fin n → Letter}
    {d : Fin n → ℝ} {i : Fin n} {s q : ℝ} {y : Fin n → Plane}
    {G : ScalarStressKernel 2 (Fin 2)}

/-- All marks except the distinguished one stay off the plane. -/
structure Path (d : Fin n → ℝ) (i : Fin n) (σ : ℝ) (b : ℝ → Fin n → ℝ) : Prop where
  continuous : Continuous b
  origin : b 0 = d
  center : ∀ s, 0 ≤ s → b s i = 0
  injective : ∀ s, 0 ≤ s → Function.Injective (b s)
  away : ∀ s, 0 < s → ∀ j, b s j ≠ σ*s

def Covered (L : Fin n → Letter) (i : Fin n) (q : ℝ) : Prop :=
  ∀ y ∈ tsupport (L i).plane, plateAt q =ᶠ[𝓝 (Axis.Transfer.planeComplex y)] fun _ => 1

variable {σ : ℝ} {b : ℝ → Fin n → ℝ}

theorem Path.fixed (h : Path d i σ b) : Function.Injective d ∧ d i = 0 := by
  rw [← h.origin]
  exact ⟨h.injective _ le_rfl,h.center _ le_rfl⟩

theorem Path.traces (hb : Path d i σ b) (hσ : σ = 1 ∨ σ = -1)
    (hg : Fields G) (hq : 0 < q) (hc : Covered L i q) :
    ∃ C ≥ (0:ℝ), (∀ᶠ s in 𝓝[>] 0, ∀ y ∈ pack L, |reading G L q (b s) (σ*s) y| ≤ C) ∧
      ∀ y ∈ pack L, ∃ c : ℝ,
        Tendsto (fun s => reading G L q (b s) (σ*s) y) (𝓝[>] 0) (𝓝 c) ∧
        Tendsto (fun s => reading G L q d (σ*s) y) (𝓝[>] 0) (𝓝 c) := by
  let e (u : ℝ × (Fin n → Plane)) := stamp (b u.1) u.2
  let K := e '' (Icc (0:ℝ) 1 ×ˢ pack L)
  have he : Continuous e :=
    stamp_continuous.comp ((hb.continuous.comp continuous_fst).prodMk continuous_snd)
  have hk : IsCompact K := (isCompact_Icc.prod (pack_compact L)).image he
  have hi : ∀ z ∈ K, Function.Injective z := by
    rintro _ ⟨⟨s,y⟩,⟨hs,_⟩,rfl⟩
    exact stamp_injective (hb.injective _ hs.1) _
  have hm (j : Fin n) : (∀ z ∈ K, z j 0 = 0 ∧
      plateAt q =ᶠ[𝓝 ⟨z j 1,z j 2⟩] fun _ => 1) ∨ (∀ z ∈ K, z j 0 ≠ 0) := by
    by_cases h : j = i
    · subst j
      left
      rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
      change stamp (b s) y i 0 = 0 ∧
        plateAt q =ᶠ[𝓝 ⟨stamp (b s) y i 1,stamp (b s) y i 2⟩] fun _ => 1
      rw [stamp_time,stamp_space]
      exact ⟨hb.center s hs.1,hc _ (hy i (mem_univ _))⟩
    · right
      rintro _ ⟨⟨s,y⟩,⟨hs,_⟩,rfl⟩ hz
      exact h (hb.injective s hs.1 (((stamp_time _ _ _).symm.trans hz).trans
        (hb.center s hs.1).symm))
  obtain ⟨F,hF,ht⟩ := Traction.plane_traces hg (color L) hk hi
    (plateAt_smooth q) (plateAt_compact hq) hm σ hσ
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hF
  have hw (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ pack L) : stamp (b s) y ∈ K :=
    ⟨(s,y),⟨hs,hy⟩,rfl⟩
  have hI : ∀ᶠ s in 𝓝[>] 0, s ∈ Icc (0:ℝ) 1 :=
    by filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs using ⟨hs.1.le,hs.2⟩
  refine ⟨|C|+1,add_nonneg (abs_nonneg _) zero_le_one,?_,?_⟩
  · filter_upwards [hI,Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with s hs hh
    intro y hy
    have hz := hw s hs y hy
    have hd : dist (F (stamp (b s) y)) (reading G L q (b s) (σ*s) y) < 1 := hh _ hz
    have hb' := hC _ hz
    have hi' := dist_triangle (reading G L q (b s) (σ*s) y) (F (stamp (b s) y)) 0
    rw [dist_comm _ (F _),dist_zero_right,dist_zero_right,Real.norm_eq_abs] at hi'
    linarith only [hi',hb',hd,le_abs_self C]
  intro y hy
  have h₀ : stamp d y ∈ K := hb.origin ▸ hw 0 ⟨le_rfl,zero_le_one⟩ y hy
  refine ⟨F (stamp d y),?_,ht.tendsto_at h₀⟩
  have ha : Tendsto (fun s => stamp (b s) y) (𝓝[>] 0) (𝓝[K] (stamp d y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hI.mono fun s hs => hw s hs y hy⟩
    have ha' := (he.comp (continuous_id.prodMk (continuous_const (y := y)))).tendsto 0
    simpa only [Function.comp_def,e,id_eq,hb.origin] using ha'.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hf := (hF (stamp d y) h₀).tendsto.comp ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hI,Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε),
    Metric.tendsto_nhds.mp hf _ (half_pos hε)] with s hs h₁ h₂
  refine (dist_triangle _ (F (stamp (b s) y)) _).trans_lt ?_
  rw [dist_comm _ (F _),← add_halves ε]
  exact add_lt_add (h₁ _ (hw s hs y hy)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
