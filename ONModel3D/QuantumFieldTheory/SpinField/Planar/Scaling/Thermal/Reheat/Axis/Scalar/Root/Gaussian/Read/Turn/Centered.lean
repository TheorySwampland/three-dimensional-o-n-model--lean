module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The centered limiting reading is a linear function of the strain, it is
covariant, and its average over the public design is the limit of the
averaged roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight affine)
open scoped Topology

variable (W : Grid.Window) (H : Grid.Marks) {k : ℕ} {M : ℝ} {t : Spacing}
variable {S : LatticeFamily} {Q : FieldLaw 2} {ρ : ℝ} {n : ℕ}
variable {O : Stress.Tensor} {g₀ : SpinGroup 3} {A B : Stress.Tensor} {ω : Grid.Net.Public H}
    {l : Fin n → Fin 2} {y : Config 2 n} {V U : ℝ}

open scoped Classical in
/-- The limit of the uncentered root, or zero if it does not exist. -/
def value (S : LatticeFamily) (Q : FieldLaw 2) (k : ℕ) (M : ℝ) (t : Spacing) (A : Stress.Tensor)
    (ω : Grid.Net.Public H) (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  if h : ∃ V, Reads W H S Q k M t A ω l y V then h.choose else 0

theorem Scene.value (h : Scene S Q k M t ρ) (A : Stress.Tensor) (ω : Grid.Net.Public H)
    (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) :
    Reads W H S Q k M t A ω l y (value W H S Q k M t A ω l y) := by
  have he := h.reads W H A ω l hy
  rw [Turn.value,dite_eq_left he]
  exact he.choose_spec

/-- The limit of the centered root. -/
def centered (S : LatticeFamily) (Q : FieldLaw 2) (k : ℕ) (M : ℝ) (t : Spacing)
    (A : Stress.Tensor) (ω : Grid.Net.Public H) (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  value W H S Q k M t A ω l y -
    value W H S Q k M t A ω Fin.elim0 (Fin.elim0 : Config 2 0) * wordValue Q l y

private theorem apart_empty (ρ : ℝ) : Apart ρ (Fin.elim0 : Config 2 0) :=
  ⟨fun i => i.elim0,fun i => i.elim0⟩

/-- The centered reading as a linear form in the strain. -/
def Scene.form (h : Scene S Q k M t ρ) (ω : Grid.Net.Public H) (l : Fin n → Fin 2)
    (hy : Apart (2*ρ) y) : Stress.Tensor →ₗ[ℝ] ℝ where
  toFun A := centered W H S Q k M t A ω l y
  map_add' A B := by
    have h₁ := ((h.value W H (A+B) ω l hy).unique W H h
      ((h.value W H A ω l hy).add W H h (h.value W H B ω l hy)))
    have h₂ := ((h.value W H (A+B) ω Fin.elim0 (apart_empty _)).unique W H h
      ((h.value W H A ω Fin.elim0 (apart_empty _)).add W H h
        (h.value W H B ω Fin.elim0 (apart_empty _))))
    rw [centered,centered,centered,h₁,h₂]
    ring
  map_smul' s A := by
    have h₁ := ((h.value W H (s • A) ω l hy).unique W H h ((h.value W H A ω l hy).smul W H s))
    have h₂ := ((h.value W H (s • A) ω Fin.elim0 (apart_empty _)).unique W H h
      ((h.value W H A ω Fin.elim0 (apart_empty _)).smul W H s))
    rw [centered,centered,h₁,h₂,RingHom.id_apply,smul_eq_mul]
    ring

theorem Scene.centered_turn (h : Scene S Q k M t ρ) (hO : Oᵀ * O = 1)
    (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (A : Stress.Tensor) (ω : Grid.Net.Public H)
    (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) (hy' : Apart (2*ρ) (fun i => O *ᵥ y i)) :
    centered W H S Q k M t (O * A * Oᵀ) (act H g₀ ω) l (fun i => O *ᵥ y i) =
      centered W H S Q k M t A ω l y := by
  have h₁ := (h.value W H (O * A * Oᵀ) (act H g₀ ω) l hy').unique W H h
    ((h.value W H A ω l hy).turn W H h hO h₀ hy hy')
  have he : (fun i => O *ᵥ (Fin.elim0 : Config 2 0) i) = Fin.elim0 := funext fun i => i.elim0
  have h₂ := (h.value W H A ω Fin.elim0 (apart_empty _)).turn W H h hO h₀ (apart_empty _)
    (by rw [he]; exact apart_empty _)
  rw [he] at h₂
  rw [centered,centered,h₁,h.word_turn hO,
    (h.value W H (O * A * Oᵀ) (act H g₀ ω) Fin.elim0 (apart_empty _)).unique W H h h₂]

theorem Scene.average (h : Scene S Q k M t ρ) (p : Part) (l : Fin n → Fin 2)
    (hy : Apart (2*ρ) y) :
    Integrable (fun ω => centered W H S Q k M t (polarization p) ω l y)
      (Grid.Net.law H).toMeasure ∧
    ∀ r : NetRow S Q y t, Tendsto (fun j => entry (r.b j) (r.z j)
      (fun σ => ∫ ω, centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω σ
        ∂(Grid.Net.law H).toMeasure) l (r.w j)) atTop
          (𝓝 (∫ ω, centered W H S Q k M t (polarization p) ω l y ∂(Grid.Net.law H).toMeasure)) := by
  obtain ⟨η,c,C,hη,hc,hC,hg⟩ := h.growth
  have hS := h.raw
  have hk := h.rate
  have hM := h.depth
  have hρ := h.positive
  have hρ' := h.small
  have hsize := h.size
  let y₀ : Config 2 0 := Fin.elim0
  have hy₀ : Apart (2*ρ) y₀ := apart_empty _
  let V (ω : Grid.Net.Public H) := Turn.value W H S Q k M t (polarization p) ω l y
  let U (ω : Grid.Net.Public H) := Turn.value W H S Q k M t (polarization p) ω Fin.elim0 y₀
  let E := wordValue Q l y
  have hV (ω) := h.value W H (polarization p) ω l hy
  have hU (ω) := h.value W H (polarization p) ω Fin.elim0 hy₀
  have hE := h.word l hy
  obtain ⟨B,hB,hent⟩ := entry_bound (S := S) hg hη hc hC hρ hρ'
  obtain ⟨A,hA,hbound⟩ := centeredRoot_bound W H k hk hM p
  suffices hh : ∀ r : NetRow S Q y t,
      Integrable (fun ω => V ω - U ω * E) (Grid.Net.law H).toMeasure ∧
      Tendsto (fun j => entry (r.b j) (r.z j)
        (fun σ => ∫ ω, centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω σ
          ∂(Grid.Net.law H).toMeasure) l (r.w j)) atTop
            (𝓝 (∫ ω, (V ω - U ω * E) ∂(Grid.Net.law H).toMeasure)) by
    obtain ⟨r⟩ := h.exists_net y
    exact ⟨(hh r).1,fun r => (hh r).2⟩
  intro r
  let r₀ : NetRow S Q y₀ t := {
    b := r.b, a := r.a, z := r.z, w := fun _ => Fin.elim0, real := r.real
    near := by
      rw [show (fun j => position (r.a j) ∘ (Fin.elim0 : Fin 0 → Site)) = fun _ => y₀ from
        funext fun _ => Subsingleton.elim _ _]
      exact tendsto_const_nhds
    ℓ := r.ℓ, exact := r.exact }
  have hℓ : ∀ᶠ j in atTop, 4 ≤ r.ℓ j ∧ (r.a j).val * (⌊ρ * (r.a j).val⁻¹⌋₊ : ℕ) ≤ ρ ∧
      Grid.Net.reach (r.ℓ j) M ≤ ⌊ρ * (r.a j).val⁻¹⌋₊ :=
    net_size t hM hρ hsize r
  have hnear := r.apart hρ hy
  have hone := hE r.toRow
  have hpoint (ω) : Tendsto (fun j => entry (r.b j) (r.z j)
      (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω) l (r.w j)) atTop
        (𝓝 (V ω - U ω * E)) := by
    refine ((hV ω r).sub ((hU ω r₀).mul hone)).congr fun j => ?_
    exact (entry_centered (r.b j) (r.z j) l (r.w j)
      (centeredRoot_local W H k (by linarith) hM p (r.b j) (r.ℓ j) ω).1).symm
  have hdom : ∀ᶠ j in atTop, ∀ ω, ‖entry (r.b j) (r.z j)
      (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω) l (r.w j)‖ ≤ B^n * A := by
    filter_upwards [hℓ,hent Q r.b r.a r.z r.real,hnear] with j hj he hn ω
    obtain ⟨hc,hdep⟩ := centeredRoot_local W H k (by linarith) hM p (r.b j) (r.ℓ j) ω
    have hc' : Continuous (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω) :=
      hc.sub continuous_const
    refine (he n l (r.w j) hn _ hj.2.1 _ hc' (hdep.mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset hj.2.2)))).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB n))
    exact (project_first (r.b j) _ hc').trans (hbound (r.b j) (r.ℓ j) hj.1 ω)
  have havg (j : ℕ) (hj : 4 ≤ r.ℓ j) := entry_average (Grid.Net.law H) (r.b j) (r.z j) l (r.w j)
    (centeredRoot_measurable W H k (XY.freeState (r.b j)) M p (r.ℓ j))
    (fun ω => (((centeredRoot_local W H k (by linarith) hM p (r.b j) (r.ℓ j) ω).1.sub
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _) :
        Integrable (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω)
          (XY.freeState (r.b j)).toMeasure)) (hbound (r.b j) (r.ℓ j) hj)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (Grid.Net.law H).toMeasure) (fun _ => B^n * A)
    (hℓ.mono fun j hj => (havg j hj.1).1) (hdom.mono fun j hj => .of_forall hj)
    (integrable_const _) (.of_forall hpoint)
  refine ⟨?_,hlim.congr' (hℓ.mono fun j hj => (havg j hj.1).2.symm)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hℓ.and hdom)
  have hpoint' (ω) := (tendsto_add_atTop_iff_nat N).mpr (hpoint ω)
  refine (integrable_const (B^n * A)).mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (havg (j+N) (hN (j+N) (by omega)).1.1).1) (.of_forall hpoint'))
      (.of_forall fun ω => ?_)
  exact le_of_tendsto (hpoint' ω).norm (.of_forall fun j => (hN (j+N) (by omega)).2 ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
