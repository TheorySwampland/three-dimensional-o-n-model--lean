module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Smear.Curl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Average.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subtract a prepared real gradient from a near-closed polar trial.
The resulting power law first holds at the physical mirror and then
for the centered cubic scalar returned to the lattice iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor_mono borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow Translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open NonGaussian (betaChi)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit System)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {ν : Stress.Fixed.Construction.Mesh.Grid.Law}

variable [CompleteSpace H] {Θ : Conjugation H}
local notation "T" => unitRadial J l p
local notation "N₀" => fun i => ⌊R i⌋₊

open Roll (Fee)

variable [CompleteSpace P.E] {M : Translation H} {L : Ladder (layer (unitRadial J l p))}
    (h : Labels C (fun i => ⌊R i⌋₊) j J l p a A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Tendsto R u atTop) (hl : Levels (unitRadial J l p))
    (he : Excludes ν C R j J l p a) (hL : WallFilter.Action.Acts M J l p L)
    (sm : Law.Smooth M p) (hsli : Shift.Sliding C (fun i => ⌊R i⌋₊) j M)
    (hr : Law.Reflects Θ J l p) (hj : ∀ z, Θ.act (j z) = j z)
    (hg : Table.Generated C (fun i => ⌊R i⌋₊) j Θ J l p a)
include h hν ht hs hl he hL sm hsli hr hj hg

theorem Labels.remove :
    ∃ d > (4:ℝ), ∃ B > (0:ℝ), ∃ D > (0:ℝ),
      ∀ (V : ℕ → Fin 3 → Observable) (e : ℕ → ℝ),
        (∀ᶠ n in u, Trial ν (R n) (V n) ∧ Curled (R n) (V n) (e n)) → Tendsto e u (𝓝 0) →
        ∃ X : ℕ → Observable, (∀ᶠ n in u, Fee (R n) D (X n)) ∧
          ∀ i, Decay ν u R a d B (fun n => V n i-grad (R n) (X n) i) := by
  classical
  obtain ⟨d,hd,hgap⟩ := hl.gap 4
  have hA := h.price
  have ha := h.positive
  let c : ℝ := (hl.finite 4).toFinset.card
  have hc : 0 ≤ c := Nat.cast_nonneg _
  obtain ⟨D,hD,hprep⟩ := Table.uniform hl (Table.smooth hν ht hs h hg)
    (by positivity : 0 ≤ c*(a*A))
  refine ⟨d,hd,a^d*(A+A*D),by positivity,D,hD,fun V e hv hε => ?_⟩
  have hn : Tendsto N₀ u atTop := tendsto_nat_floor_atTop.comp hs
  have hV := hv.mono fun _ h => h.1
  obtain ⟨v,hv',hread⟩ := h.triple hs hV
  have hc' := Represents.closed h.heat hL sm hsli ht hn (Average.mesh hs) ha one_pos hl
    hread (trial_priced hs hV) (Smear.curl_zero hν ht hs hε hv)
  have hr' := Law.label_real hr h.heat hj ha (hread 2)
  obtain ⟨z,hz,hz',hb,hsol⟩ := Law.solution hr h.heat hl hL ha hr' (he V hV v hread) hc'
  have hbound : ‖z‖ ≤ c*(a*A) := hb.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv' 2) ha.le) hc)
  obtain ⟨X,hX,x,hx,hpart⟩ := hprep z hz hz' hbound
  have hpriced := Roll.gradient_priced hs hX
  choose y hy hy' using fun i => h.vector D hD _ (hpriced i)
  have hder (i) := Represents.gradient h.heat hL sm hsli ht hn (Average.mesh hs) ha hD hl
    hx (Roll.priced hs hX) (hy' i)
  have hzero := Law.residual hl L hpart hsol hder
  refine ⟨X,hX,fun i => ?_⟩
  have hp := trial_priced hs hV i
  have hq := hpriced i
  have hsub := (hread i).sub (hy' i) (hp.mono fun _ h => h.1) (hq.mono fun _ h => h.1)
  refine hsub.decay hν hs h.heat hl h.radius ?_ hgap (hzero i)
    ((norm_sub_le _ _).trans (add_le_add (hv' i) (hy i)))
  filter_upwards [hp,hq] with n h₁ h₂
  exact ⟨h₁.1.sub h₂.1,fun _ _ hh => congrArg₂ (·-·) (h₁.2.1 hh) (h₂.2.1 hh)⟩

theorem Labels.laws : ∃ b d q B, MirrorLaws ν u R b d q B := by
  obtain ⟨d,hd,K,hK,hp⟩ := h.polar hν hs hl he
  obtain ⟨q,hq,B,hB,D,hD,hc⟩ := h.remove hν ht hs hl he hL sm hsli hr hj hg
  obtain ⟨F,hF,hf⟩ := Average.cost ht
  let v := (q+4)/2
  have hv : 4 < v := by unfold v; linarith
  obtain ⟨b,hb,G,hG,hg'⟩ := Average.decay hν ht hs h.positive hv
    (by unfold v; linarith : v < q) hB.le D
  let H₀ := max K (max G (F*D))
  have hr' := h.positive.trans_le hb
  have h₁ : K ≤ H₀ := le_max_left ..
  have h₂ : G ≤ H₀ := (le_max_left ..).trans (le_max_right ..)
  have h₃ : F*D ≤ H₀ := (le_max_right ..).trans (le_max_right ..)
  refine ⟨b,d,v,H₀,hr',hd,hv,hK.le.trans h₁,fun V hV i =>
    (hp V hV i).enlarge h.positive hb h₁,fun V e hV hε => ?_⟩
  obtain ⟨X,hX,hY⟩ := hc V e hV hε
  refine ⟨fun n => Average.center (X n),?_,fun i => ?_⟩
  · filter_upwards [hs.eventually_ge_atTop 2,hX] with n hn hx
    obtain ⟨hx',hc'⟩ := Average.centered hν hx
    exact ⟨hx',hc',(hf _ hn _ hD.le _ hx).trans h₃⟩
  have hZ := hg' V X ((hV.and hX).mono fun _ h => ⟨h.1.1,h.2⟩) hY i
  exact hZ.enlarge hr' le_rfl h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
