module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report

/-! Build one sequence of magnetic records before passing to a visit
subsequence. Off the visit, enlarge only the graph range used in the
constant term, so that each fixed plain lattice word is eventually read. -/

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
    {ν : Collision.State} {hν : IsFreeBoundaryState betaChi ν}
    {a : ℕ → Spacing} {P : F.Tone → ℝ} {u : ℕ → ℝ} {d : ℕ → X}

omit [NormedSpace ℝ X] in
/-- A detector that agrees locally with a null sequence permits a
global divergent continuation of the active graph threshold. -/
theorem extend (hu : Meet.PositiveScale atTop u)
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] d)
    (hr : Room l (Measured.cost d u 1) A N) :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧ L =ᶠ[l] A := by
  obtain ⟨r,hr₀,he⟩ := hd
  have h : Meet.Small atTop r u := ⟨hr₀,hu.zero,hu.pos.mono fun _ h => h.le⟩
  let q := Meet.window (Measured.cost r u 1)
  have ht : Tendsto q atTop atTop := (h.positive hu.pos one_pos).window_top
  refine ⟨fun n => max (A n) (q n),tendsto_atTop_mono (fun _ => le_max_right _ _) ht,?_⟩
  filter_upwards [he,hr.graphs 1] with n hn hx
  rw [Nat.cast_one,one_mul] at hx
  refine max_eq_left ?_
  unfold q Meet.window Measured.cost Meet.scale
  rw [hn]
  exact hx

theorem construct (hu : Meet.PositiveScale atTop u)
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] d)
    (hr : Room l (Measured.cost d u 1) A N)
    (hβ : 0 < β) (hc : 1 ≤ F.cost) (hP : ∀ t, P t ≤ load F 0 t)
    (hC : 1 ≤ C) (hH : 0 ≤ H) (hb : Crude l F.size A N p C H)
    (hs : Steps l F A N p P) (ht : Restores l hν F a A N p P)
    (hm : ∀ i, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, Measurable
      ((region F.size (A s) C j).indicator (fun t => p s j t i x))) :
    ∃ v z, Matches l (chart F) A N (weigh F β p) v C ∧
      Identify.Reads hν F β a z ∧
      Data l (chart F) A N (raw (chart F) z A N v) z v := by
  obtain ⟨L,hL,hL'⟩ := extend hu hd hr
  have hw := weigh_crude hb hc hβ.le
  have hH' := add_nonneg hH (abs_nonneg (log (Flow.markPrice F.ratio.val)))
  obtain ⟨v,hv⟩ := assemble F.size_nonneg F.measurable_tone hH' hw (weigh_measurable β hm)
  let z := endpoint hν F hβ.le a L N v
  refine ⟨v,z,hv,Identify.reads hν hβ.le a hL (fun s => origin (v s (N s))),?_⟩
  exact hv.data hC hH' hr (hs.sharp hP hβ) hw (endpoint_zero hν F hβ.le a hL' N v)
    (ht.terminal hβ.le hP hC hr hL' hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
