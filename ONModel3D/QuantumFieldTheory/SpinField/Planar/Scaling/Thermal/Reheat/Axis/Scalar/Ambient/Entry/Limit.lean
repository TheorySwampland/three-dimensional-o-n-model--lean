module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Adjustment.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Move

/-! The dyadic lattice columns converge strongly to the corresponding continuum report at every physical location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh

open Stress.Shear.Net.Law

open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Recovery.Strong.Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

open QFTInfra.Foundation
open Equator.Rigid.Special.Axis.Divergence.Field (entry vector Covariant)
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos span span_physical span_pos span_large)
open Adjustment (adjusted adjusted_exact adjusted_le adjusted_limit)
open Stress.Shear.Net (Space)
open Recovery.Plane.Transport (embed)
open Selection.Letter.Packet.Field.Annulus (move)
open StatisticalMechanics
open scoped InnerProductSpace

variable {η c C : ℝ} (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (d : Design)

theorem count_one (d : Design) : 1 ≤ (d.k:ℝ) := by linarith only [d.hk]

def scale (j : ℕ) : Spacing := ⟨fraction j,fraction_pos _⟩

def block (d : Design) (Q : FieldLaw 2) (j : ℕ) :=
  entry Q d.window (Grid.heights d.k d.height) d.k (count_one d) (d.trim j) (scale j)

def row (d : Design) (β : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :=
  vector (XY.freeState β).toMeasure (d.column β a j i t)

def ratio (a : Spacing) (j : ℕ) := (fraction j / (a.val * span a j))^3

theorem ratio_limit (ha : Vanishing a) (j : ℕ) :
    Tendsto (fun n => ratio (a n) j) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := fraction j)).div (span_physical ha j)
    (fraction_pos j).ne').pow 3
  rwa [div_self (fraction_pos j).ne',one_pow] at h

theorem row_eq (β : Length.Band) (a : Spacing) (j : ℕ) (hs : 4 ≤ span a j) (i t : Fin 3) :
    row d β a j i t =
      ratio a j • Sensor.intensity d.k (scale j) •
        ∫ ω, vector (XY.freeState β).toMeasure (Lattice.sample d.window (Grid.heights d.k d.height)
          d.k β (span a j) (d.trim j) i t ω) ∂(Grid.Net.law (Grid.heights d.k d.height)).toMeasure := by
  have h := Lattice.vector_sample d.window (Grid.heights d.k d.height) β d.hk hs
    (d.trim_one j) i t (d.column_continuous β a j i t) (s := (a.val^3)⁻¹) (fun _ => rfl)
  rw [row,h,smul_smul]
  congr 1
  unfold ratio Sensor.intensity
  change _ = (fraction j / (a.val * span a j))^3 * ((d.k:ℝ)^3 * (fraction j)⁻¹^3)
  have ha := a.property.ne'
  have hf := (fraction_pos j).ne'
  have hs' := (span_pos a j).ne'
  field_simp

include hS hg hη hc hC in
theorem block_covariant (hQ : Q ∈ family S) (j : ℕ) :
    Covariant Q (block d Q j) :=
  covariant hS hg hη hc hC hQ d.window (Grid.heights d.k d.height) d.k (count_one d)
    (d.trim_one j) (scale j)

include r hS h hg hη hc hC

/-- The common coupling remains valid along each adjusted subrow. -/
theorem root_limit (j : ℕ) (i t : Fin 3) :
    Tendsto (fun n => embed (r.mesh n) (row d (b n) (a n) (j+1) i t)) atTop
      (𝓝 (embed r.field (block d Q (j+1) 0 i t))) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  let p := a ∘ s
  let e (n : ℕ) := adjusted (p n) j
  have hp := (Adjustment.row h hs)
  have hx := adjusted_limit hp.fine j
  have hx' : Tendsto (fun n => (e n).val / (p n).val) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hx.inv₀ one_ne_zero
  obtain ⟨k,hk,hk'⟩ := hp.change_mesh hS hg hη hc hx'
  have hr := Adjustment.coupling (Adjustment.restrict (Adjustment.restrict r hs) hk.tendsto_atTop)
    hS hk' (fun _ => adjusted_le _ _) (hx.comp hk.tendsto_atTop)
  let ℓ n := span (p (k n)) (j+1)
  have hn : ∀ᶠ n in atTop, 4 ≤ ℓ n :=
    ((span_large hp.fine (j+1)).comp hk.tendsto_atTop).eventually_ge_atTop 4
  have he : ∀ᶠ n in atTop, ((e ∘ k) n).val * ℓ n = (scale (j+1)).val :=
    .of_forall fun _ => adjusted_exact _ _
  have ht := Passage.mean hr hS hk' hg hη hc hC d.window (Grid.heights d.k d.height)
    d.k (count_one d) (scale (j+1)) he d.hk (d.trim_one (j+1)) hn i t
  have hlim := ((ratio_limit hp.fine (j+1)).comp hk.tendsto_atTop).smul ht
  rw [one_smul] at hlim
  refine ⟨k,hlim.congr' ?_⟩
  filter_upwards [hn] with n hn
  rw [row_eq d _ (a (s (k n))) _ hn]
  exact (map_smul (embed (r.mesh (s (k n)))) _ _).symm

theorem column_limit (j : ℕ) (i t : Fin 3) {u : ℕ → Site} {x : Point 2}
    (hx : Tendsto (fun n => Recovery.location (a n) (u n)) atTop (𝓝 x)) :
    Tendsto (fun n => embed ((Surface.Plane.shift_preserves (b n) (u n)).comp (r.mesh n))
        (row d (b n) (a n) (j+1) i t)) atTop (𝓝 (embed r.field (block d Q (j+1) x i t))) := by
  have hr := Surface.Plane.shifted r hS h hx
  have hm := block_covariant hS hg hη hc hC d (show Q ∈ family S from ⟨b,a,z,h⟩) (j+1)
  have he : embed hr.field (block d Q (j+1) 0 i t) = embed r.field (block d Q (j+1) x i t) := by
    have hw := hm.move x 0 i t
    rw [add_zero] at hw
    rw [← hw]
    exact Lp.compMeasurePreserving_comp_apply _ (hm.moves x) r.field
  rw [← he]
  exact root_limit hr hS h hg hη hc hC d j i t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry
end
