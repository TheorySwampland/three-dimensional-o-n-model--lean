module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit

/-! The coarse ternary ladder, the stationary field and the moving
observations can be taken on the very same sequence of cells. The
two approximations use the original harmonic alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Chain.Scale.Report.Gain.Ladder (tri tri_top Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {η ε' : ℝ}

theorem synchronized_with (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hc : (joint hν S p Q c).NeBot)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (hi : Invariant ψ) (hε : 0 < ε')
    (hsel : ∀ ε > (0:ℝ), Selected hν hS p Q (Equator.Law.dimension p Q) c hψ.interior ε η)
    (P : Tag.Gain → ℝ → Prop)
    (hP : ∀ e, ∃ z > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) z, P e ξ) :
    let Δ := Equator.Law.dimension p Q
    ∃ (e : Tag.Gain) (ξ : ℝ) (q r : ℕ)
      (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
      (ε d : ℝ) (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
    0 < ξ ∧ P e ξ ∧ ε ∈ Set.Ioc (0:ℝ) ε' ∧ Adapted f R ρ ∧ HarmonicStart R ∧
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ α > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) (1/4),
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      ∀ᶠ j : ℕ in atTop, let m := tri j
        Prepared hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D m ∧
        Runs hν hS p Q c h hψ.interior ξ g m ((width m:ℝ)^Δ) t D η := by
  intro Δ
  obtain ⟨ε₀,hε₀,hp₀⟩ := packet hν hS hp hQ hw
  obtain ⟨e,z,hz,hz'⟩ := hsel _ (lt_min hε hε₀)
  obtain ⟨b,hb,hb'⟩ := hP e
  obtain ⟨ξ,hξ,hf⟩ := hp₀ e hc hψ hi _ (lt_min hz hb)
  have hpξ := hb' ξ ⟨hξ.1,hξ.2.trans (min_le_right _ _)⟩
  obtain ⟨q,r,A,fa,ma,sa,na,f,R,d,h,ρ,ha,hR,τ',hτ',hs⟩ :=
    hz' ξ ⟨hξ.1,hξ.2.trans (min_le_left _ _)⟩
  obtain ⟨θ,hθ,δ,hδ,τ₀,hτ₀,hpacket⟩ := hf h (min_le_right _ _) ha
  refine ⟨e,ξ,q,r,A,fa,ma,sa,na,f,R,_,d,h,ρ,hξ.1,hpξ,⟨lt_min hε hε₀,min_le_left _ _⟩,ha,hR,
    θ,hθ,δ,hδ,min τ₀ τ',⟨lt_min hτ₀.1 hτ',(min_le_left _ _).trans hτ₀.2⟩,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,hprep⟩ :=
    hpacket τ ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩ α hα γ hγ
  obtain ⟨_,hstable⟩ := hD.stable
  refine ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,?_⟩
  filter_upwards [tri_top.eventually hprep,hs g D hstable] with j hP hrun
  exact ⟨hP,hrun θ _ t ((min_le_left _ _).trans (hτ.2.trans (min_le_right _ _)))
    hP.joint.rule hP.calibrated⟩

theorem synchronized (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hc : (joint hν S p Q c).NeBot)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (hi : Invariant ψ) (hε : 0 < ε')
    (hsel : ∀ ε > (0:ℝ), Selected hν hS p Q (Equator.Law.dimension p Q) c hψ.interior ε η) :
    let Δ := Equator.Law.dimension p Q
    ∃ (e : Tag.Gain) (ξ : ℝ) (q r : ℕ)
      (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
      (ε d : ℝ) (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
    0 < ξ ∧ ε ∈ Set.Ioc (0:ℝ) ε' ∧ Adapted f R ρ ∧ HarmonicStart R ∧
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ α > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) (1/4),
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      ∀ᶠ j : ℕ in atTop, let m := tri j
        Prepared hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D m ∧
        Runs hν hS p Q c h hψ.interior ξ g m ((width m:ℝ)^Δ) t D η := by
  simpa only [true_and] using synchronized_with hν hS hp hQ hw hc hψ hi hε hsel
    (fun _ _ => True) (fun _ => ⟨1,one_pos,fun _ _ => trivial⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
