module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Step

/-! The measured trajectory is common to all visiting filters even when their higher coefficients differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w ε : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {C : V → G →L[ℝ] V}
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

variable {z : ℕ → V} {r : ℕ → X →L[ℝ] G}

/-- A position defined entirely by zeroth order measurements. -/
def point (S : ReferenceData X E V U T) (C : V → G →L[ℝ] V)
    (z : ℕ → V) (r : ℕ → X →L[ℝ] G) (d : ℕ → X) (n : ℕ) : E :=
  S.detector (z n + C (z n) (r n (d n)) - S.Z 0)

def Match (raw : Family ℕ X V) (R : Family ℕ X (X →L[ℝ] G)) (u : Family ℕ X X)
    (z : ℕ → V) (r : ℕ → X →L[ℝ] G) (d : ℕ → X) (n : ℕ) : Prop :=
  origin (raw n) = z n ∧ origin (R n) = r n ∧ origin (u n) = d n

theorem position_eq [CompleteSpace V] {i : ℕ → ℕ} (hc : HasFPowerSeriesAt C c (S.Z 0))
    (ho : Tendsto (fun n => origin (raw (i n))) l (𝓝 (S.Z 0)))
    (he : ∀ᶠ n in l, Match raw R u z r d (i n)) :
    ∀ᶠ n in l, position S c raw R u (i n) = point S C z r d (i n) := by
  filter_upwards [origin_field (p := raw ∘ i) hc ho,he] with n hn hh
  obtain ⟨hp,hR,hu⟩ := hh
  have h₀ : origin (multiplier (S.Z 0) c raw R (i n)) =
      (C (z (i n))).comp (r (i n)) := by
    change (atTable c (S.Z 0) raw ⋄ R) (i n) 0 (fun _ => 0) = _
    rw [Series.chain, Series.diag,Finset.sum_range_one]
    change (origin (substitute c (S.Z 0) (raw (i n)))).comp (origin (R (i n))) = _
    simp only [Function.comp_apply] at hn
    rw [hn,hp,hR]
  let B := multiplier (S.Z 0) c raw R
  have h₁ : origin (Series.apply B u (i n)) = C (z (i n)) (r (i n) (d (i n))) := by
    rw [origin,Series.apply,Series.diag,Finset.sum_range_one]
    change origin (B (i n)) (origin (u (i n))) = _
    rw [show origin (B (i n)) = _ from h₀,hu]
    rfl
  change S.detector (origin (raw (i n)) + origin (Series.apply B u (i n)) - S.Z 0) = _
  rw [hp,h₁]
  rfl


variable [FiniteDimensional ℝ X]

theorem remeasure {x y : ℕ → E} (v : Residue.Layer S b F h l x w ε X Λ)
    (he : ∀ᶠ n in l, x n = y n) (he' : ∀ᶠ n in l, x (n+1) = y (n+1)) :
    Nonempty (Residue.Layer S b F h l y w ε X Λ) := by
  refine ⟨{v with base := ?_, measured := ?_}⟩
  · filter_upwards [he,v.base] with n hn hb
    exact hn.symm.trans hb
  · filter_upwards [he,he',v.measured] with n hn hn' hm
    rw [hm,hn,hn']

theorem at_point [CompleteSpace V]
    (hc : HasFPowerSeriesAt C c (S.Z 0))
    (ho : Tendsto (fun n => origin (raw n)) l (𝓝 (S.Z 0)))
    (hp : BoundedCoeff l raw) (hs : Adjacent l w d raw)
    (hw : Tendsto w l (𝓝 0)) (hd : d =O[l] w)
    (he : ∀ᶠ n in l, Match raw R u z r d n ∧ Match raw R u z r d (n+1))
    (hv : Nonempty (Residue.Layer S b F h l (position S c raw R u) w ε X Λ)) :
    Nonempty (Residue.Layer S b F h l (point S C z r d) w ε X Λ) := by
  obtain ⟨v⟩ := hv
  exact remeasure v (position_eq (i := id) hc ho (he.mono fun _ hi => hi.1))
    (position_eq (i := fun n => n+1) hc (hs.limit hp hw hd ho) (he.mono fun _ hi => hi.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
