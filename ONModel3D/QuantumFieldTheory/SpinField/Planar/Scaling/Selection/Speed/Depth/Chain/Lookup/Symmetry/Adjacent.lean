module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Depth

/-! The two adjacent restart histories use the same field and the same
terminal probabilities. Contracting their squared gap gives a summable
allowance for passing their one-site laws to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {A J : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ : ℝ} (h : Tag.Fits ν ε f R e d)
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

private theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν δ (row h ψ freq g m z U L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) (n : ℕ) :
    let D := fun L => combine (extent m n) (combine m L)
    let F := joint hν S p μ c
    Sphere.Wall.Near ν D F ψ e.val freq δ
      (fun L => Tag.average (longer h ψ freq g m z U n L)) ∧
    Sphere.Wall.Near ν D F ψ e.val freq δ
      (fun L => Tag.average (shorter h ψ freq g m z U n L)) := by
  have ht : Tendsto (combine m) (joint hν S p μ c) (joint hν S p μ c) :=
    Tagged.revisit hν hS hp hμ hΔ hc m 1
  have hv := (ha (n+1)).and (ht.eventually (ha n))
  refine Filter.eventually_and.mp ?_
  filter_upwards [hv] with L hL
  let Q := Tag.ideal ν ψ f R h.continuous e freq
  have he := Tagged.comparison Q (longer h ψ freq g m z U n L)
    (row h ψ freq g m z U L (n+1)) (Tagged.same_width L n)
    (longer_read h ψ freq g m z U n L) hL.1
  have hi := Tag.ideal_calibrated ν ψ f R h.continuous e freq (combine (extent m n) (combine m L))
  exact ⟨hi.bound (he.global 0) 0,hi.bound (hL.2.global 0) 0⟩

variable [Fintype J]

theorem adjacent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (t : ℝ) (hb : Balanced U)
    (hready : ∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L))
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν δ
      (row h ψ freq g m ((width m:ℝ)^Δ) U L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)))
    (he : Lookup.Wall.Contract hν S (μ.map fun ω => c.val • ω) Δ ψ f e freq δ t g m (1/4) U) :
    Adjacent h ψ freq g m ((width m:ℝ)^Δ) U (joint hν S p μ c) := by
  let z := (width m:ℝ)^Δ
  refine of_step h ψ freq g m z U hν fun n η hη => ?_
  have ht : Tendsto id (joint hν S p μ c) atTop :=
    tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hrow := Recovery.Letter.Restart.adjacent h freq (Lookup.update ψ f g m z U)
    hν hS hp hμ (scales hΔ) ht (along.mono_left inf_le_left) hψ n
  choose X Y hX hY using hrow
  obtain ⟨hn,hn'⟩ := near h hν hS hp hμ hΔ hc freq g m z ha n
  have hs : ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m z t (combine (extent m n) (combine m L)) := by
    filter_upwards [hready (n+2)] with L hL
    exact (congrFun (Tagged.Depth.width_eq m n) L).symm ▸ hL
  have hv := he (P := longer h ψ freq g m z U n) (Q := shorter h ψ freq g m z U n)
    (Tagged.Depth.tendsto hν hS hp hμ hΔ hc m n) (Tagged.Depth.dilation hν hS hp hμ hΔ hc m n)
    (Tagged.Depth.field hν hS hp hμ hΔ hc m n) hX (fun L => (aligned h ψ freq g m z U n L hb).1)
    hY (fun L => (aligned h ψ freq g m z U n L hb).2) hn hn' hs
    (fun L => gap_all h ψ freq g m z U n L hν) η hη
  filter_upwards [hv] with L hL
  rw [next]
  simpa only [mul_one_div,gap,z] using hL

omit [MeasurableSpace A] in
theorem weaken {hν : IsFreeBoundaryState betaChi ν} {freq t θ θ' : ℝ} {g : J → RealTest} {m : ℕ}
    (hθ : θ ≤ θ') (he : Lookup.Wall.Contract hν S μ Δ ψ f e freq δ t g m θ U) :
    Lookup.Wall.Contract hν S μ Δ ψ f e freq δ t g m θ' U := by
  intro l _ D P Q X Y hD hz hl hP hp hQ hq hn hn' hr hs η hη
  filter_upwards [he hD hz hl hP hp hQ hq hn hn' hr hs η hη] with k hk
  exact hk.trans (add_le_add (mul_le_mul_of_nonneg_left hθ
    (integral_nonneg fun _ => sq_nonneg _)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
