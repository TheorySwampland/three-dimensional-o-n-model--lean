module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Construct

/-! Encode the measured reading on all retained graphs. Off the visit
the ordinary lattice words still use the original spin moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology
open Finset Real
open Critical NonGaussian
open Selection.Path (origin)

variable {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {β δ C H : ℝ} {A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {P : F.Tone → ℝ}
    {u : ℕ → ℝ} {d : ℕ → X} {ν : Collision.State} {a : ℕ → Spacing}

structure Records (l : Filter ℕ) (F : Flow.Frame κ) (β : ℝ) (A : ℕ → ℝ)
    (r : ℕ → F.Tone → ℝ) (z : ℕ → Table.Map F.Tone) : Prop where
  active : ∀ᶠ s in l, ∀ t, F.size t ≤ A s → z s t = (load F β t)⁻¹ * r s t
  zero : ∀ᶠ s in l, ∀ t, A s < (chart F).size t → (chart F).read t (z s) = 0

/-- For the total function of time we only use entries up to unit norm.
The graph price puts every retained reading within this range. -/
def limited {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (hf : Measurable f) : Table.Map Ω :=
  let D := {t | ‖f t‖ ≤ 1}
  Table.ofBound (D.indicator f) (hf.indicator (measurableSet_le hf.norm measurable_const)) 1
    fun t => by
      by_cases ht : t ∈ D
      · rw [Set.indicator_of_mem ht]
        exact ht
      rw [Set.indicator_of_notMem ht,norm_zero]
      exact zero_le_one

theorem limited_eq {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) {t : Ω}
    (ht : ‖f t‖ ≤ 1) : limited f hf t = f t :=
  Set.indicator_of_mem (s := {t | ‖f t‖ ≤ 1}) ht f

omit [NormedSpace ℝ X] in
theorem recording (hν : IsFreeBoundaryState betaChi ν)
    (hu : Meet.PositiveScale atTop u) (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] d)
    (hr : Room l (Measured.cost d u 1) A N)
    (hβ : 0 ≤ β) (hm : ∀ s, Measurable (r s))
    (hb : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      |r s t| ≤ load F 0 t ∧ (Flow.Plain t.val.val → r s t = Identify.lattice hν (a s) t.val.val)) :
    ∃ z, Records l F β A r z ∧ Identify.Reads hν F β a z := by
  classical
  obtain ⟨L,hL,hL'⟩ := extend hu hd hr
  let f := fun s t => (load F β t)⁻¹ * r s t
  have hf (s) : Measurable (f s) := (measurable_load F β).inv.mul (hm s)
  let v := fun s => limited (f s) (hf s)
  let z := fun s => Identify.record hν F hβ (a s) (L s) (v s)
  refine ⟨z,⟨?_,?_⟩,Identify.reads hν hβ a hL v⟩
  · filter_upwards [hL',hb] with s he hs t ht
    obtain ⟨h₁,h₂⟩ := hs t ht
    simp only [z,Identify.record_eq,he,ite_eq_left ht]
    by_cases hp : Flow.Plain t.val.val
    · rw [ite_eq_left hp,h₂ hp,div_eq_inv_mul]
      rfl
    rw [ite_eq_right hp]
    refine limited_eq (hf s) (t := t) ?_
    exact normalize_drop (F := F) (P := load F 0) (t := t) (x := r s t)
      (fun _ => le_rfl) hβ zero_le_one (by rw [Real.norm_eq_abs,one_mul]; exact h₁)
  filter_upwards [hL'] with s he t ht
  change A s < F.size t at ht
  change z s t = 0
  simp only [z,Identify.record_eq,he,ite_eq_right (not_le.mpr ht)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
