module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Applied

/-! The later column, calibration and stationary response share a
single long table. All analytic representatives use the same formal series. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter MeasureTheory Module Reference Letter Selection.Residue
open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram)
open Flow.Slot (table)
open Letter.Period.Magnetic.Print (scaled)
open Recovery.Letter
open UniqueCFT.Rigidity.Arc (scalar complexSeries QuotientRing)
open Selection.Path
open Radial.Magnetic.Word
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {sp : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)} (l : Layout hν S p sp e u) (z : Stationary v)
    {σ : ℝ} (W : Fields z.coordinates (Δ+2*σ))
    {η θ : Flow.Wide} {H : ℝ → ℝ} {β s₀ ℓ γ δ : ℝ}
    {x : ℕ → Modes v}


open Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst)

variable [Nonempty κ] {k : ℕ}
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ < 1) (ha : Selection.Return.Local.Smooth.Available z.setup)
    (hs : Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^l.a)^k)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst l z W η)


include hS hp hQ hΔ ha hs hc hk he hη hr

theorem Layout.late (hw : Equator.Rigid.Measured ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hu : 0 < η.val) (hb : θ.val = η.val*(1/2))
    (hbu : θ.val < η.val) (hg : η.val < γ) (hδ : 0 < δ) (ht : γ+2*δ ≤ 1)
    (hx : ∃ q : ℕ → Modes v, Tendsto q atTop (𝓝 0) ∧ q =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    {J : ℕ → ℝ}
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ)
      (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1) J) :
    ∀ᶠ j : ℕ in atTop, 0 < j ∧ ∃ d₀ : κ → Outside →₀ ℝ,
      Wall hν S p sp l.R e (averaged sp.system sp.orthogonal e l.c) (averaged sp.system sp.orthogonal e d₀) l.A l.M l.C l.δ (width m ^ j) ∧
      ∀ᶠ k : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∃ g : Template sp e u z.setup.orthonormalBasis l.R l.A (width m) j
        (averaged sp.system sp.orthogonal e l.c) (averaged sp.system sp.orthogonal e d₀),
        g.frame.ends.unit.val = ((width m:ℝ)^k)⁻¹ ∧ g.frame.cost = T ∧ g.PointRows ∧
        Flow.Room.Spacious g.frame g.tuning g.frame.bound ∧
        (∀ u ≥ (0:ℝ), ∃ z₀, Recorded hν S p l.R e (averaged sp.system sp.orthogonal e l.c) (averaged sp.system sp.orthogonal e d₀) l.A (width m ^ j) g.frame s₀ ℓ
          (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1) J u z₀) ∧
        ∃ (B : Module.End (MvPowerSeries (Fin z.rank) ℝ) (κ → (MvPowerSeries (Fin z.rank) ℝ))) (Y : Flow.Family → (MvPowerSeries (Fin z.rank) ℝ)),
          (∀ y, gram g.frame W.form (B y) = y) ∧ Y = Print.canonical g.book g.frame W.form B ∧
          g.book.Printed W.form B g.frame Y ∧
          (∀ (v : Flow.Wide) i, constantCoeff (scaled g.frame Y v.val i) =
            g.frame.slice (table g.result) v.width i) ∧
          ∀ z₀ : ℕ → Table.Map g.frame.Tone,
            Identify.Reads hν g.frame η.val (mesh s₀ ℓ) z₀ →
            (∀ Z : (Fin z.rank → ℝ) → Table.Map g.frame.Tone,
              AnalyticAt ℝ Z 0 → Z 0 = g.frame.slice (table g.result) θ.width →
              (∀ i, complexSeries (Fin z.rank) (scaled g.frame Y θ.val i) - scalar (fun y => Z y i) ∈
                forceIdeal (fun k => complexSeries (Fin z.rank) (z.coordinates.drift k))) →
              ∃ y ρ, Returns z.setup z.coordinates g.result.data η γ
                (g.frame.widen θ.val η.val ∘ Z ∘ z.setup.orthonormalBasis.toBasis.equivFunL)
                ν S p H β s₀ ℓ z₀ y ρ x) →
            HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have hw₀ : 1 < width m := by
    rw [he]
    exact one_lt_pow₀ (one_lt_pow₀ (by decide : 1 < (3:ℕ)) l.depth.ne') hk.ne'
  refine (l.recorded z.setup.orthonormalBasis hS hp hQ hℓ hβ hH hv hx hJ hw₀).mono ?_
  intro j hj
  obtain ⟨hj,d₀,hwall,hrest⟩ := hj
  refine ⟨hj,d₀,hwall,?_⟩
  filter_upwards [hrest] with i hi
  filter_upwards [hi] with T hT
  obtain ⟨g,hτ,hcost,hp',hs',hz⟩ := hT
  obtain ⟨B,Y,hB,hcanon,hY,h₂⟩ := g.long_print l z W
  exact ⟨g,hτ,hcost,hp',hs',hz,B,Y,hB,hcanon,hY,h₂,l.compare z W g hS hp hQ hΔ ha hs hc
    hk he hη hr hw hℓ hβ hH hv hu hb hbu hg hδ ht hs' hp' hx hB hY h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
