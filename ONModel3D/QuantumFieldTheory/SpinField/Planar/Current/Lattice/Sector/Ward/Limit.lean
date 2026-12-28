module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Result

/-!
# Bounds on the faces from the limiting functional

A bound for the functional at all limit points of a face holds on the
lattice face up to an arbitrary error. Otherwise the worst sites would have
a limit point where the bound fails.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Construction.Displacement.Fold (M)
open Scaling.Collision (cell)
open Lattice.Bound (Base)
open Functional (Word mirror spinAt bondAt)
open Overlap (head position_mirror mirror_continuous cell_tendsto hyper_atTop)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b : ℕ}
  {r h : ℕ → ℕ} {p : Point 2}

/-- The pair of equal spins at mirror positions. -/
def double (p : Point 2) : Word := spinAt 0 p + spinAt 0 (mirror p)

theorem three_word (i : Fin 3) (q : Point 2) :
    Functional.word ![.inr i, .inl 0, .inl 0] ![q, p, mirror p] = bondAt i q + double p := by
  unfold Functional.word
  rw [Fin.univ_val_map]
  rfl

theorem two_word : Functional.word ![.inl 0, .inl 1] ![mirror p, p] =
    spinAt 0 (mirror p) + spinAt 1 p := by
  unfold Functional.word
  rw [Fin.univ_val_map]
  rfl

theorem mirror_ne (hp : 0 < p 0) : p ≠ mirror p := by
  intro h
  have h₀ := congrFun h 0
  rw [Functional.mirror_zero_coord] at h₀
  linarith only [h₀, hp]

theorem mirror_cell_tendsto (hr : Tendsto r atTop atTop) (p : Point 2) :
    Tendsto (fun j => position (mesh (r j)) (M (cell (mesh (r j)) p))) atTop (𝓝 (mirror p)) := by
  simp only [position_mirror]
  exact (mirror_continuous.tendsto p).comp (cell_tendsto hr p)

/-- One face word converges along moving sites of the bond. -/
theorem face_tendsto (hm : Moves ν z a b r h) (hr : Tendsto r atTop atTop) (hp : 0 < p 0)
    (i : Fin 3) {q : Point 2} (h₁ : q ≠ p) (h₂ : q ≠ mirror p) {y : ℕ → Site}
    (hy : Tendsto (fun j => position (mesh (r j)) (y j)) (hyperfilter ℕ) (𝓝 q)) :
    Tendsto (fun j => face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i (y j))
      (hyperfilter ℕ) (𝓝 (functional ν z a b r h (bondAt i q + double p))) := by
  have hi : Function.Injective ![q, p, mirror p] := by
    have h₃ := mirror_ne hp
    intro c d hcd
    fin_cases c <;> fin_cases d <;> simp_all [eq_comm]
  have ht : Tendsto (fun j => position (mesh (r j)) ∘
      ![y j, cell (mesh (r j)) p, M (cell (mesh (r j)) p)]) (hyperfilter ℕ)
        (𝓝 ![q, p, mirror p]) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · exact hy
    · exact (cell_tendsto hr p).mono_left hyper_atTop
    · exact (mirror_cell_tendsto hr p).mono_left hyper_atTop
  have hh := hm ![.inr i, .inl 0, .inl 0] _ hi _ ht
  rwa [three_word] at hh

/-- The left side of the identity. -/
theorem varied_tendsto (hm : Moves ν z a b r h) (hr : Tendsto r atTop atTop) (hp : 0 < p 0) :
    Tendsto (fun j => ratio ν a b r h (fun _ => head z (r j) ![.inl 0, .inl 1]
      ![M (cell (mesh (r j)) p), cell (mesh (r j)) p]) j) (hyperfilter ℕ)
        (𝓝 (functional ν z a b r h (spinAt 0 (mirror p) + spinAt 1 p))) := by
  have hi : Function.Injective ![mirror p, p] := by
    have h₃ := mirror_ne hp
    intro c d hcd
    fin_cases c <;> fin_cases d <;> simp_all [eq_comm]
  have ht : Tendsto (fun j => position (mesh (r j)) ∘
      ![M (cell (mesh (r j)) p), cell (mesh (r j)) p]) (hyperfilter ℕ) (𝓝 ![mirror p, p]) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · exact (mirror_cell_tendsto hr p).mono_left hyper_atTop
    · exact (cell_tendsto hr p).mono_left hyper_atTop
  have hh := hm ![.inl 0, .inl 1] _ hi _ ht
  rwa [two_word] at hh

/-- Coordinates in units of the resolution. -/
theorem position_site {n : ℕ} (hn : 0 < n) (s t u : ℤ) :
    position (mesh n) (site (s, t, u)) = ![(s : ℝ) / n, (t : ℝ) / n, (u : ℝ) / n] := by
  funext k
  change (mesh n).val * ((site (s, t, u) k : ℤ) : ℝ) = _
  rw [mesh_val hn]
  fin_cases k <;> simp [site] <;> ring

/-- A family of sites with bounded coordinates has a limit point with the
limits of the coordinates. -/
theorem exists_limit {s t u : ℕ → ℤ} {R : ℝ}
    (hs : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), |(s j : ℝ) / r j| ≤ R)
    (ht : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), |(t j : ℝ) / r j| ≤ R)
    (hu : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), |(u j : ℝ) / r j| ≤ R)
    (hr : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), 0 < r j) :
    ∃ q₀ q₁ q₂ : ℝ, Tendsto (fun j => (s j : ℝ) / r j) (hyperfilter ℕ) (𝓝 q₀) ∧
      Tendsto (fun j => (t j : ℝ) / r j) (hyperfilter ℕ) (𝓝 q₁) ∧
      Tendsto (fun j => (u j : ℝ) / r j) (hyperfilter ℕ) (𝓝 q₂) ∧
      Tendsto (fun j => position (mesh (r j)) (site (s j, t j, u j))) (hyperfilter ℕ)
        (𝓝 ![q₀, q₁, q₂]) := by
  have h₀ := tends_limit hs
  have h₁ := tends_limit ht
  have h₂ := tends_limit hu
  refine ⟨_, _, _, h₀, h₁, h₂, ?_⟩
  refine Tendsto.congr' (hr.mono fun j hj => (position_site hj _ _ _).symm) ?_
  refine tendsto_pi_nhds.mpr fun k => ?_
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂

/-- The bound on a lattice face, up to an error. The faces are families of
index triples Y with bounded coordinates. -/
theorem face_bound (hm : Moves ν z a b r h) (hr : Tendsto r atTop atTop) (hp : 0 < p 0)
    (i : Fin 3) {Y : ℕ → Set (ℤ × ℤ × ℤ)} {R B : ℝ}
    (hR : ∀ᶠ j in atTop, ∀ y ∈ Y j, |(y.1 : ℝ) / r j| ≤ R ∧ |(y.2.1 : ℝ) / r j| ≤ R ∧
      |(y.2.2 : ℝ) / r j| ≤ R)
    (hB : ∀ (y : ℕ → ℤ × ℤ × ℤ) (q₀ q₁ q₂ : ℝ),
      (∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ Y j) →
      Tendsto (fun j => ((y j).1 : ℝ) / r j) (hyperfilter ℕ) (𝓝 q₀) →
      Tendsto (fun j => ((y j).2.1 : ℝ) / r j) (hyperfilter ℕ) (𝓝 q₁) →
      Tendsto (fun j => ((y j).2.2 : ℝ) / r j) (hyperfilter ℕ) (𝓝 q₂) →
        ![q₀, q₁, q₂] ≠ p ∧ ![q₀, q₁, q₂] ≠ mirror p ∧
          |functional ν z a b r h (bondAt i ![q₀, q₁, q₂] + double p)| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ y ∈ Y j,
      |face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i (site y)| ≤ B + δ := by
  classical
  by_contra hc
  have hf : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∃ y ∈ Y j, B + δ <
      |face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i (site y)| := by
    have h₁ := Ultrafilter.eventually_not.mpr hc
    filter_upwards [h₁] with j hj
    push Not at hj
    exact hj
  let y (j : ℕ) : ℤ × ℤ × ℤ := if hj : ∃ y ∈ Y j, B + δ <
      |face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i (site y)|
    then hj.choose else 0
  have hy : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ Y j ∧ B + δ <
      |face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i (site (y j))| := by
    filter_upwards [hf] with j hj
    simp only [y, dite_eq_left hj]
    exact hj.choose_spec
  have hyR := (hyper_le hR).and hy
  obtain ⟨q₀, q₁, q₂, h₀, h₁, h₂, h₃⟩ := exists_limit (r := r) (R := R) (s := fun j => (y j).1)
    (t := fun j => (y j).2.1) (u := fun j => (y j).2.2)
    (hyR.mono fun j hj => (hj.1 _ hj.2.1).1) (hyR.mono fun j hj => (hj.1 _ hj.2.1).2.1)
    (hyR.mono fun j hj => (hj.1 _ hj.2.1).2.2) (hyper_le (hr.eventually_gt_atTop 0))
  obtain ⟨k₁, k₂, k₃⟩ := hB y q₀ q₁ q₂ (hy.mono fun j hj => hj.1) h₀ h₁ h₂
  have ht := (face_tendsto hm hr hp i k₁ k₂ h₃).abs
  have hl := ge_of_tendsto ht (hy.mono fun j hj => hj.2.le)
  linarith only [hl, k₃, hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
