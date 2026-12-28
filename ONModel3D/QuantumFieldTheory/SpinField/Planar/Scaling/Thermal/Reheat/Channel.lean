module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Inversion

/-! The local comparison on the heated rows implies inversion of the
canonical component kernel. The same law is used for its radial
resolution and both lattice tests of the singlet energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
  {η c C Δ : ℝ} {V : Set (Point 2)}

theorem Inversion.conformal (hi : Inversion S Y Δ V) (hS : IsRawField S)
    (hY : Y ∈ family S) (hd : Scales Y Δ)
    (ho : IsOpen V) (hn : V.Nonempty) (hz : 0 ∉ V) (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V) :
    Conformal (componentKernel Y) Δ := by
  obtain ⟨_, _, _, h⟩ := hY
  exact h.conformal_of_charges hS hd ho hn hz hv (hi.comparison h hS)

theorem ChannelTests.of_rows (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hi : ∀ Y ∈ Infrared.cluster P (profile P), Scales Y (axisDimension Y) →
      ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧ Set.MapsTo UniqueCFT.Kelvin.inv V V ∧
        RowInversion T q u h.pos P (profile P) Y (axisDimension Y) V)
    (hr : ResolutionTests S (h.lattice hS) P η) :
    ChannelTests (h.lattice hS) P η := by
  have hm := ho.cluster_subset hS h hT hq hz hl hg hc
  apply hr.channelTests hS ho hm
  intro Y hY hd
  obtain ⟨V, hopen, hn, h₀, hv, he⟩ := hi Y hY hd
  exact (he.inversion hS h hT hq hz hl ho hg hc).conformal hS (hm hY) hd hopen hn h₀ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
