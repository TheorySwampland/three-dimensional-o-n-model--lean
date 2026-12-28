module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Propagation

/-! One Gram matrix at offset ten. The two test vectors must
be represented in a common physical space. Orthogonality to the
nonzero reference vector then removes the complete reflected norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Selection.Threshold Critical MeasureTheory NonGaussian Filter Stress.Fixed
open scoped InnerProductSpace Topology

structure Image (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (X Y : ℕ → Observable) where
  P : Fiber.{0,0}
  complete : CompleteSpace P.E
  vacuum : P.E
  chart : Chart P vacuum
  x : P.E
  y : P.E
  left : Plane chart ν n X x
  right : Plane chart ν n Y y
  xx : Tendsto (fun i => pairing ν (n i) (X i) (X i)) atTop (𝓝 ⟪x,x⟫_ℝ)
  xy : Tendsto (fun i => pairing ν (n i) (X i) (Y i)) atTop (𝓝 ⟪x,y⟫_ℝ)
  yy : Tendsto (fun i => pairing ν (n i) (Y i) (Y i)) atTop (𝓝 ⟪y,y⟫_ℝ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {d e q α : ℝ}
  {n r : ℕ → ℕ} {X Y : ℕ → Observable}

theorem Image.zero (I : Image ν n X Y) (hg : Gap I.P I.vacuum d)
    (hx : Packet ν d n r X) (hy : Packet ν d n r Y)
    (hz : ∀ i, pairing ν (n i) (X i) (Y i) = 0)
    (hq : 0 < q) (hp : Tendsto (fun i => pairing ν (n i) (Y i) (Y i)) atTop (𝓝 q)) :
    Tendsto (fun i => pairing ν (n i) (X i) (X i)) atTop (𝓝 0) := by
  let _ := I.complete
  have hh : ⟪I.y,I.y⟫_ℝ ≠ 0 := by rw [tendsto_nhds_unique I.yy hp]; exact hq.ne'
  have hxy := tendsto_nhds_unique I.xy
    (tendsto_const_nhds.congr (fun i => (hz i).symm))
  obtain ⟨c,hc⟩ := Plane.collinear hg hx hy I.left I.right
    (fun he => hh (by rw [he,inner_zero_left]))
  rw [hc,real_inner_smul_left] at hxy
  have hv : I.x = 0 := hc.trans (by rw [(mul_eq_zero.mp hxy).resolve_right hh,zero_smul])
  simpa only [hv,inner_zero_left] using I.xx

theorem Image.contradiction (I : Image ν n X (fun i => bond ν (n i)))
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hg : Gap I.P I.vacuum d)
    (hx : Packet ν d n r X) (hy : Packet ν d n r (fun i => bond ν (n i)))
    (hs : Unit.Scale ν n e) (hz : ∀ i, Scalar.meter ν (n i) (X i) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hl : ∀ i, δ ≤ prediction (X i) (n i)) : False := by
  have hh := I.zero hg hx hy (fun i => pairing_null hν (hz i))
    (by positivity : 0 < ((20:ℝ)^(-e))^2) (pairing_limit hν hs)
  exact hδ.not_ge (ge_of_tendsto' (hx.vanishes hν ht hh) hl)

/-- A common physical realization on a further subsequence.
The parameters are respectively the growth allowance on the probes
and the required additional width of the simple magnetic band. -/
def Reads (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (f : RealTest) (s : Set ℝ) (a b : ℝ) : Prop :=
  ∀ (n : ℕ → ℕ) (hp : ∀ i, 0 < n i) (Q : FieldLaw 2) (e : ℝ), StrictMono n →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (n i) (hp i))) Q →
    e ∈ s → Unit.Scale ν n e →
    ∀ r X Y, Packet ν (e+a) n r X → Packet ν (e+a) n r Y →
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ I : Image ν (n ∘ v) (X ∘ v) (Y ∘ v),
      Gap I.P I.vacuum (e+b)

theorem eliminates (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist)
    (ha : 0 < α) (hc : Reads ν S f s α α) : Scalar.Eliminates ν α := by
  by_contra h
  obtain ⟨k,C,U,L,hb⟩ := Scalar.bound hν hS hf hs he ht
  obtain ⟨n,r,X,Q,e,hp,hQ,he',hscale,hx,hz,δ,hδ,hl⟩ := Mirror.select hν hS hf hs hb h
  have hy := hx.reference hν ha hb hscale
  obtain ⟨v,hv,I,hg⟩ := hc n hp Q e hx.strict hQ he' hscale r X _ hx hy
  exact I.contradiction (e := e) hν ht hg (hx.reindex hv) (hy.reindex hv)
    (fun t ht' => (hscale t ht').comp hv.tendsto_atTop)
    (fun i => hz (v i)) hδ (fun i => hl (v i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
