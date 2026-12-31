module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal.Swap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal.Swap
import Mathlib.Tactic.FinCases

/-! After exchanging the time and first spatial coordinates, the
same two unit vectors compute all the transverse displacements
and every nonnegative increment in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics hiding translate translate_add
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open CenterPlane
open Stiffness.Markov (lower upper reindex)
open Recovery.Plane.Sheet.Mirror (half reflection)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae translate project readLp_inner
  translate_upper translate_add)
open Recovery.Plane.Sheet.Mirror.Horizontal (future_shift chart chart_side chart_apply chart_embedding)
open scoped ComplexConjugate

variable {F G : Config → ℂ}

theorem transfer (β : Band) {d : ℤ} (hd : 0 ≤ d)
    (hF : Measurable[observed 2 (half false 0 0)] F)
    (hG : Measurable[observed 2 (half true 0 d)] G) (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 0 d σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1) :
    ∃ x y : Whole β, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ (n : ℕ) (b : Site) (hb : b 0 = 0),
      (∫ σ, F σ * G (shift (Pi.single (0 : Fin 3) (n : ℤ) + b) σ) ∂(XY.freeState β).toMeasure) =
        inner ℂ x (Cone.spatial β b hb ((forward β ^ (d.toNat+n)) y)) := by
  let U (σ : Config) := conj (F σ)
  let V := translate (-d) G
  have hU : Measurable[observed 2 (lower 0 0)] U := Complex.continuous_conj.measurable.comp hF
  have hUb : Bounded U := by
    obtain ⟨C, hC⟩ := hFb
    exact ⟨C, fun σ => by simpa only [U, Complex.norm_conj] using hC σ⟩
  have hUr : ‖∫ σ, U σ * conj (U (reflection 0 0 σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 := by
    simpa only [← integral_conj, map_mul, U] using
      (show ‖conj (∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂(XY.freeState β).toMeasure)‖ ≤ 1 by
        rwa [Complex.norm_conj])
  have hV : Measurable[observed 2 (upper 0 0)] V := by
    have h := translate_upper (c := d) hG (-d)
    rw [show -d+d = (0 : ℤ) by omega] at h
    exact h
  have hVb : Bounded V := hGb.comp _
  have hVr : ‖∫ σ, V σ * conj (V (reflection 0 0 σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 := by
    simpa only [V, Mirror.Horizontal.centered_square β d (hG.mono (observed_le 2 _) le_rfl)] using hGr
  let u := readLp (XY.freeState β) U hU hUb
  let x := project u
  let y := project (readLp (XY.freeState β) V hV hVb)
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 (XY.freeState β).toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨U, hU.stronglyMeasurable, readLp_ae (XY.freeState β) U hU hUb⟩
  refine ⟨x, y, Mirror.Horizontal.project_le_one β (b := false) hU hUb hUr,
    Mirror.Horizontal.project_le_one β (b := true) hV hVb hVr, ?_⟩
  intro n b hb
  let N := d.toNat + n
  let W := translate (N : ℤ) V
  have hW : Measurable[observed 2 (upper 0 0)] W := by
    have h₀ : Measurable[observed 2 (upper 0 (N : ℤ))] W := by
      simpa only [add_zero] using translate_upper hV (N : ℤ)
    exact h₀.mono (observed_mono fun _ hz => (Int.natCast_nonneg N).trans hz) le_rfl
  have hWb : Bounded W := hVb.comp _
  have hWn : W = translate (n : ℤ) G := by
    dsimp only [W, N, V]
    rw [translate_add, Nat.cast_add, Int.toNat_of_nonneg hd]
    congr 1
    omega
  have hshift := future_shift b hb hW
  let v := readLp (XY.freeState β) (W ∘ shift b) hshift (hWb.comp _)
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 (XY.freeState β).toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_, hshift.stronglyMeasurable, readLp_ae (XY.freeState β) _ _ _⟩
  have hsp : project v = Cone.spatial β b hb ((forward β ^ N) y) :=
    (Mirror.Horizontal.project_shifted_future β b hb hW hWb).trans
      (congrArg (Cone.spatial β b hb) (Mirror.Time.future_read β N V hV hVb hW))
  calc
    _ = inner ℂ u v := by
      simp only [u, v, readLp_inner, U, Complex.star_def, starRingEnd_self_apply,
        Function.comp_apply, hWn]
      apply integral_congr_ae (.of_forall fun σ => ?_)
      congr 2
      funext i
      change σ ((Pi.single 0 (n : ℤ) + b : Site) + i) =
        σ (b + ((Pi.single 0 (n : ℤ) : Site) + i))
      rw [add_comm (Pi.single 0 (n : ℤ)) b, add_assoc]
    _ = inner ℂ u (project v).val := Mirror.Time.cross_inner β hu hv
    _ = inner ℂ x (project v) :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm
    _ = _ := by rw [hsp]

private theorem chart_shift (m : ℤ) (v : Site) (σ : Config) :
    reindex (chart m) (shift (fun i => v (Equiv.swap (0 : Fin 3) 1 i)) σ) =
      shift v (reindex (chart m) σ) := by
  funext x
  change σ ((fun i => v (Equiv.swap (0 : Fin 3) 1 i)) + chart m x) =
    σ (chart m (v+x))
  apply congrArg σ
  funext i
  simp only [chart_apply, Pi.add_apply]
  rw [add_left_comm]

theorem swap (β : Band) (m n : ℤ)
    (hF : Measurable[observed 2 (half false 1 m)] F)
    (hG : Measurable[observed 2 (half true 1 n)] G)
    (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 1 m σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 1 n σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1) :
    ∃ F' G' : Config → ℂ, Bounded F' ∧ Bounded G' ∧
      Measurable[observed 2 (half false 0 0)] F' ∧
      Measurable[observed 2 (half true 0 (n-m))] G' ∧
      ‖∫ σ, F' σ * conj (F' (reflection 0 0 σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 ∧
      ‖∫ σ, G' σ * conj (G' (reflection 0 (n-m) σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 ∧
      ∀ v : Site, (∫ σ, F σ * G (shift v σ) ∂(XY.freeState β).toMeasure) =
        ∫ σ, F' σ * G' (shift (fun i => v (Equiv.swap (0 : Fin 3) 1 i)) σ) ∂(XY.freeState β).toMeasure := by
  refine ⟨F ∘ reindex (chart m), G ∘ reindex (chart m), hFb.comp _, hGb.comp _,
    (sub_self m) ▸ chart_side m m false hF, chart_side m n true hG,
    ?_, ?_, fun v => ?_⟩
  · simpa only [sub_self] using (show ‖∫ σ, (F ∘ reindex (chart m)) σ *
        conj ((F ∘ reindex (chart m)) (reflection 0 (m-m) σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 by
      rwa [Mirror.Horizontal.reflected_integral β m m F])
  · rwa [Mirror.Horizontal.reflected_integral β m n G]
  have h := (Mirror.Horizontal.chart_preserving β m).integral_comp (chart_embedding m)
    (fun σ => F σ * G (shift v σ))
  simpa only [Function.comp_apply, chart_shift] using h.symm

theorem axial (β : Band) {m n : ℤ} (hmn : m ≤ n)
    (hF : Measurable[observed 2 (half false 1 m)] F)
    (hG : Measurable[observed 2 (half true 1 n)] G)
    (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 1 m σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 1 n σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1) :
    ∃ x y : Whole β, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ (k : ℕ) (b : Site) (hb : b 0 = 0),
      (∫ σ, F σ *
        G (shift (fun i => (Pi.single 0 (k : ℤ) + b : Site) (Equiv.swap (0 : Fin 3) 1 i)) σ)
        ∂(XY.freeState β).toMeasure) =
      inner ℂ x (Cone.spatial β b hb ((forward β ^ ((n-m).toNat+k)) y)) := by
  obtain ⟨F', G', hF'b, hG'b, hF', hG', hF'r, hG'r, hswap⟩ :=
    swap β m n hF hG hFb hGb hFr hGr
  obtain ⟨x, y, hx, hy, htransfer⟩ := transfer β (sub_nonneg.mpr hmn) hF' hG' hF'b hG'b hF'r hG'r
  refine ⟨x, y, hx, hy, fun k b hb => ?_⟩
  rw [hswap]
  simpa only [Equiv.swap_apply_self] using htransfer k b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner
end
