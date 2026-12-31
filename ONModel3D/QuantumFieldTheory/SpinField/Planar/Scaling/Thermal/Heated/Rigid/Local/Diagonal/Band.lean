module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Module

/-! A bounded centered reader has zero dipole response on the tangent field.
The same zero band handles a small common translation of the two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable)
open Dose.Leg (Geometry Magnetic)
open Dose.Neutral.Dipole (emptyWord vacuum shift plain)
open Horizon (Scale)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e : ℝ} {m : Scale ν S hS p Q}
    {r : Bond.Radial Q Δ μ} {l : ℕ → Observable → ℝ} {W : Ultrafilter ℕ}
    {x : Magnetic r.K Δ} {v : Point 2}

theorem good (hv : v ≠ 0) (hb : ‖v‖ ≤ 1/16) :
    Good (![v+v,v] : Config 2 2) := by
  have hn : v+v ≠ 0 := by
    rw [← two_smul ℝ v]
    exact smul_ne_zero two_ne_zero hv
  have hr := Collision.Ring.radius_le_two_norm v
  have hs := Collision.Ring.radius_le_two_norm (v+v)
  rw [interaction_radius] at hr hs
  refine ⟨Matrix.injective_pair_iff_ne.mpr (fun h => hv (add_left_cancel (h.trans (add_zero _).symm))),?_,?_⟩
  · intro j
    fin_cases j
    · exact hn
    exact hv
  intro j
  fin_cases j
  · exact hs.trans_lt (by linarith only [hb,norm_add_le v v])
  exact hr.trans_lt (by linarith only [hb])

private theorem pair_zero (D : Axial.Data r e 0)
    (hx : x ∈ Band (magneticExtension r.K) Δ 0) (hz : ⟪x,vacuum r.K Δ⟫_ℝ = 0)
    (hv : v ≠ 0) (hb : ‖v‖ ≤ 1/16) :
    ⟪x,plain r.K Δ ![v+v,v]⟫_ℝ = 0 := by
  have h := D.line.geometry
  have hf : Infrared.Channel.Floor r.K Δ e :=
    fun _ ht hu _ hp => D.profile.cutoff h ht hu hp
  let a := (1/2:ℝ) • v
  let w := (3/2:ℝ) • v
  have ha : a ≠ 0 := smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) hv
  have hr : radius a < 1/3 := by
    rw [← interaction_radius]
    refine (Collision.Ring.radius_le_two_norm _).trans_lt ?_
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hb]
  have hw : ‖w‖ < 1/3 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    linarith only [hb]
  have he : shift ![a,-a] w = ![v+v,v] := by
    funext j
    fin_cases j <;> simp [Dose.Neutral.Dipole.shift,a,w] <;> module
  have hg : Good (shift ![a,-a] w) := he.symm ▸ good hv hb
  rw [← he,hf.translate h (by linarith only [D.pos]) ha hr hw hg hx]
  exact hf.zero h D.pos ha (hr.trans (by norm_num)) hx hz

private theorem vacuum_zero (hx : m.Represents r l W x) (hz : ∀ i, l i (fun _ => 1) = 0) :
    ⟪x,vacuum r.K Δ⟫_ℝ = 0 := by
  have he (i) : m.sample r emptyWord (m.round emptyWord) i = fun _ => 1 := by
    funext σ
    exact Fin.prod_univ_zero (fun j => m.unit r i * (σ (m.round emptyWord i j)).val (emptyWord.label j))
  have ht := hx emptyWord _ (m.tracks_round emptyWord)
  simp only [he,hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem vanishes (D : Axial.Data r e 0) (hW : (W : Filter ℕ) ≤ atTop)
    (hl : Ground.Power m.u m.β l 0)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hz : ∀ i, l i (fun _ => 1) = 0) (hv : v ≠ 0) (hb : ‖v‖ ≤ 1/16)
    {a b : ℕ → Site}
    (hy : Tendsto (fun i => m.atSite i ∘ ![a i,b i]) atTop (𝓝 ![v+v,v])) :
    Tendsto (fun i => m.unit r i^2 * l i (Heat.cosine (dipole (a i) (b i)))) W (𝓝 0) := by
  obtain ⟨x,hx,he⟩ := hl.reading (m := m) r hr le_rfl (by norm_num) hW
  have h₀ := pair_zero D hx (vacuum_zero he hz) hv hb
  have ht (c : Fin 2 → Fin 2) :
      Tendsto (fun i => l i (Heat.Component.test (m.unit r i) c ![a i,b i])) W
        (𝓝 ⟪x,state (magneticExtension r.K) Δ c ![v+v,v]⟫_ℝ) := by
    have hh := he ((good hv hb).word c) (fun i => ![a i,b i]) hy
    rw [vector_eq_state] at hh
    exact hh
  rw [plain,inner_add_right] at h₀
  have hh := (ht ![0,0]).add (ht ![1,1])
  rw [h₀] at hh
  refine hh.congr' ?_
  filter_upwards [hr.filter_mono hW] with i hi
  exact (Truncate.IR.Scale.dipole_test hi _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal
end
