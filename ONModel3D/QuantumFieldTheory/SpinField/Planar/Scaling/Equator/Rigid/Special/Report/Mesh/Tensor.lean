module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Invariant

/-! Extract one real magnetic tensor at a fixed reporting width.
Its ordinary norm, transformation laws, and all translated cross
moments use exactly the same conversion subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Critical Critical.Interaction NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (pull)
open Visible.Spin (Family)
open Response (mesh)
open scoped Topology RealInnerProductSpace

variable {ν : Grid.Law} {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest}
    {n : ℕ → ℕ} {a : Spacing} {Δ M : ℝ}
    {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hr : Reconstructs (normalizedLaw Q) N J)
    (ho : OrthogonalLaw (normalizedLaw Q)) (W : Grid.Window) (H : Grid.Marks)
    {k : ℕ}

theorem witness (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hu : 0 < line Q 1) (hs : Scales Q Δ) (ha : a.val ≤ 1/2)
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) :
    ∃ (g : ℕ → ℕ) (X : Family (Ambient Q)), StrictMono g ∧
      (∀ i j, X i j ∈ Shear.Net.localSpace (normalizedLaw Q) 0 (203*a.val*M)) ∧
      (∀ i j, ‖X i j‖ ≤ Grid.entryPrice W k 2 * a.val⁻¹ ^ 3 * M^24) ∧
      (∀ i j, X i j = X j i) ∧ (∑ i, X i i) = 0 ∧
      (∀ O : Tensor, ∀ hO : O.transpose * O = 1, ∀ i j,
        Interior.turn s hr hO (X i j) = Parity.rotate O X i j) ∧
      (∀ d : Fin 2, ∀ i j, pull s ho (Interior.color d) (X i j) = X i j) ∧
      ∀ j i l {v : ℕ → Site} {x : Point 2},
        Tendsto (fun u => position (mesh (n (g u))) (v u)) atTop (𝓝 x) →
        Tendsto (fun u => (n (g u):ℝ)^6 *
          Pair.cross ν (Grid.Net.reading W ν H k ((n (g u):ℝ)*a.val) M) j i l (v u)) atTop
          (𝓝 ⟪X i j,Interior.shift s x (X l j)⟫) := by
  obtain ⟨g,c,hg',hf,hc⟩ := extract hν hS hp hn hl hu Δ a ha
  let W' := Limit.window W c
  have hk := (by norm_num : (1:ℝ) ≤ 4).trans hg
  have hd := normalized_scales hs hu
  have hm := hn.comp hg'.tendsto_atTop
  obtain ⟨hf',ht⟩ := Report.field W' H k hk a 0 hM s.regular hr hd
  refine ⟨g,tensor (normalizedLaw Q) W' H k hk M Δ a 0,hg',hf',?_,
    symmetric _ _ _ _ _ _ _ _ _,ht,?_,?_,?_⟩
  · exact tensor_bound s hr hd W H k hk hν hS hm hf hc hg hM
  · exact tensor_turn s hr hd W' H k hk hM a
  · exact tensor_color s hr hd ho W' H k hk hM a
  intro j i l v x hv
  exact cross_limit s hr hd W H k hk hν hS hm hf hc hg hM j i l hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
