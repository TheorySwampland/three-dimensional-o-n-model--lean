module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Swap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Swap

/-! Transfer a reflected pairing with an arbitrary forward and tangential translation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper reindex)
open Recovery.Plane Recovery.Plane.Sheet
open Recovery.Plane.Sheet.Mirror (half reflection)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae translate)
open Recovery.Plane.Sheet.Mirror
open Light.Plane (Whole forward)
open scoped ComplexConjugate InnerProductSpace

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} {F G : Config → ℂ}

theorem transfer (hν : IsFreeBoundaryState betaChi ν) {d : ℤ} (hd : 0 ≤ d)
    (hF : Measurable[observed 2 (half false 0 0)] F)
    (hG : Measurable[observed 2 (half true 0 d)] G) (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 0 d σ)) ∂ν.toMeasure‖ ≤ 1) :
    ∃ x y : Whole ν, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ (n : ℕ) (b : Site) (hb : b 0 = 0),
      (∫ σ, F σ * G (shift (Pi.single (0 : Fin 3) (n : ℤ) + b) σ) ∂ν.toMeasure) =
        inner ℂ x (Cone.spatial hν b hb ((forward hν ^ (d.toNat+n)) y)) := by
  let U (σ : Config) := conj (F σ)
  let V := translate (-d) G
  have hU : Measurable[observed 2 (lower 0 0)] U := Complex.continuous_conj.measurable.comp hF
  have hUb : Bounded U := by
    obtain ⟨C, hC⟩ := hFb
    exact ⟨C, fun σ => by simpa only [U, Complex.norm_conj] using hC σ⟩
  have hUr : ‖∫ σ, U σ * conj (U (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1 := by
    simpa only [← integral_conj, map_mul, U] using
      (show ‖conj (∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂ν.toMeasure)‖ ≤ 1 by
        rwa [Complex.norm_conj])
  have hV : Measurable[observed 2 (upper 0 0)] V := by
    have h := Mirror.Time.translate_upper (c := d) hG (-d)
    rw [show -d+d = (0 : ℤ) by omega] at h
    exact h
  have hVb : Bounded V := hGb.comp _
  have hVr : ‖∫ σ, V σ * conj (V (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1 := by
    simpa only [V, Horizontal.centered_square hν d (hG.mono (observed_le 2 _) le_rfl)] using hGr
  let u := readLp ν U hU hUb
  let x := Mirror.Time.project u
  let y := Mirror.Time.project (readLp ν V hV hVb)
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨U, hU.stronglyMeasurable, readLp_ae ν U hU hUb⟩
  refine ⟨x, y, Horizontal.project_le_one hν (b := false) hU hUb hUr,
    Horizontal.project_le_one hν (b := true) hV hVb hVr, ?_⟩
  intro n b hb
  let N := d.toNat + n
  let W := translate (N : ℤ) V
  have hW : Measurable[observed 2 (upper 0 0)] W := by
    have h₀ : Measurable[observed 2 (upper 0 (N : ℤ))] W := by
      simpa only [add_zero] using Mirror.Time.translate_upper hV (N : ℤ)
    exact h₀.mono (observed_mono fun _ hz => (Int.natCast_nonneg N).trans hz) le_rfl
  have hWb : Bounded W := hVb.comp _
  have hWn : W = translate (n : ℤ) G := by
    dsimp only [W, N, V]
    rw [Mirror.Time.translate_add, Nat.cast_add, Int.toNat_of_nonneg hd]
    congr 1
    omega
  have hshift := Horizontal.future_shift b hb hW
  let v := readLp ν (W ∘ shift b) hshift (hWb.comp _)
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_, hshift.stronglyMeasurable, readLp_ae ν _ _ _⟩
  have hsp : Mirror.Time.project v = Cone.spatial hν b hb ((forward hν ^ N) y) :=
    (Horizontal.project_shifted_future hν b hb hW hWb).trans
      (congrArg (Cone.spatial hν b hb) (Mirror.Time.future_read hν N V hV hVb hW))
  calc
    _ = inner ℂ u v := by
      simp only [u, v, Mirror.Time.readLp_inner, U, Complex.star_def, starRingEnd_self_apply,
        Function.comp_apply, hWn]
      apply integral_congr_ae (.of_forall fun σ => ?_)
      congr 2
      funext i
      change σ ((Pi.single 0 (n : ℤ) + b : Site) + i) =
        σ (b + ((Pi.single 0 (n : ℤ) : Site) + i))
      rw [add_comm (Pi.single 0 (n : ℤ)) b, add_assoc]
    _ = inner ℂ u (Mirror.Time.project v).val := Mirror.Time.cross_inner hν hu hv
    _ = inner ℂ x (Mirror.Time.project v) :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm
    _ = _ := by rw [hsp]

private theorem chart_shift (m : ℤ) (v : Site) (σ : Config) :
    reindex (Horizontal.chart m) (shift (fun i => v (Equiv.swap (0 : Fin 3) 1 i)) σ) =
      shift v (reindex (Horizontal.chart m) σ) := by
  funext x
  change σ ((fun i => v (Equiv.swap (0 : Fin 3) 1 i)) + Horizontal.chart m x) =
    σ (Horizontal.chart m (v+x))
  apply congrArg σ
  funext i
  simp only [Horizontal.chart_apply, Pi.add_apply]
  rw [add_left_comm]

theorem swap (hν : IsFreeBoundaryState betaChi ν) (m n : ℤ)
    (hF : Measurable[observed 2 (half false 1 m)] F)
    (hG : Measurable[observed 2 (half true 1 n)] G)
    (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 1 m σ)) ∂ν.toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 1 n σ)) ∂ν.toMeasure‖ ≤ 1) :
    ∃ F' G' : Config → ℂ, Bounded F' ∧ Bounded G' ∧
      Measurable[observed 2 (half false 0 0)] F' ∧
      Measurable[observed 2 (half true 0 (n-m))] G' ∧
      ‖∫ σ, F' σ * conj (F' (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1 ∧
      ‖∫ σ, G' σ * conj (G' (reflection 0 (n-m) σ)) ∂ν.toMeasure‖ ≤ 1 ∧
      ∀ v : Site, (∫ σ, F σ * G (shift v σ) ∂ν.toMeasure) =
        ∫ σ, F' σ * G' (shift (fun i => v (Equiv.swap (0 : Fin 3) 1 i)) σ) ∂ν.toMeasure := by
  refine ⟨F ∘ reindex (Horizontal.chart m), G ∘ reindex (Horizontal.chart m), hFb.comp _, hGb.comp _,
    (sub_self m) ▸ Horizontal.chart_side m m false hF, Horizontal.chart_side m n true hG,
    ?_, ?_, fun v => ?_⟩
  · simpa only [sub_self] using (show ‖∫ σ, (F ∘ reindex (Horizontal.chart m)) σ *
        conj ((F ∘ reindex (Horizontal.chart m)) (reflection 0 (m-m) σ)) ∂ν.toMeasure‖ ≤ 1 by
      rwa [Horizontal.reflected_integral hν m m F])
  · rwa [Horizontal.reflected_integral hν m n G]
  have h := (Horizontal.chart_preserving hν m).integral_comp (Horizontal.chart_embedding m)
    (fun σ => F σ * G (shift v σ))
  simpa only [Function.comp_apply, chart_shift] using h.symm

theorem axial (hν : IsFreeBoundaryState betaChi ν) {m n : ℤ} (hmn : m ≤ n)
    (hF : Measurable[observed 2 (half false 1 m)] F)
    (hG : Measurable[observed 2 (half true 1 n)] G)
    (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 1 m σ)) ∂ν.toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 1 n σ)) ∂ν.toMeasure‖ ≤ 1) :
    ∃ x y : Whole ν, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ (k : ℕ) (b : Site) (hb : b 0 = 0),
      (∫ σ, F σ *
        G (shift (fun i => (Pi.single 0 (k : ℤ) + b : Site) (Equiv.swap (0 : Fin 3) 1 i)) σ)
        ∂ν.toMeasure) =
      inner ℂ x (Cone.spatial hν b hb ((forward hν ^ ((n-m).toNat+k)) y)) := by
  obtain ⟨F', G', hF'b, hG'b, hF', hG', hF'r, hG'r, hswap⟩ :=
    swap hν m n hF hG hFb hGb hFr hGr
  obtain ⟨x, y, hx, hy, htransfer⟩ := transfer hν (sub_nonneg.mpr hmn) hF' hG' hF'b hG'b hF'r hG'r
  refine ⟨x, y, hx, hy, fun k b hb => ?_⟩
  rw [hswap]
  simpa only [Equiv.swap_apply_self] using htransfer k b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
