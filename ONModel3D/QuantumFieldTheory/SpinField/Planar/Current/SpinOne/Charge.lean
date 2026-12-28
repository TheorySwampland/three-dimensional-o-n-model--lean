module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Cap

/-!
# The charge of a magnetic word inside one sphere

The flux through a sphere that avoids all insertions is integrable. For
a word of spin components the narrow caps around the sphere all give
the rotation of the enclosed spins, and so does the sphere itself.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Scaling NonGaussian Filter MeasureTheory Stress.Geometry
open Current.Insertion (flow slope capSlope turn exchange)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {G : Mixed} {L : Insertion}
  {n : ℕ} {x y : Config 2 n} {c : Point 2} {r w : ℝ}

/-- The normal current of a mixed word at the radial image of a point. -/
def density (G : Mixed) (l : Fin n → Label) (x : Config 2 n) (c : Point 2) (r : ℝ)
    (q : Point 2) : ℝ :=
  ∑ i, ((radius q)⁻¹ • q) i *
    G (n + 1) (Fin.cons (vector i) l) (Fin.cons (c + r • ((radius q)⁻¹ • q)) x)

/-- The negative outward flux through a sphere. -/
def ballFlux (G : Mixed) (l : Fin n → Label) (x : Config 2 n) (c : Point 2) (r : ℝ) : ℝ :=
  -(3 / r) * ∫ q in {q | radius q < r}, density G l x c r q

/-- The sphere is nondegenerate and avoids all insertions. -/
structure Avoids (x : Config 2 n) (c : Point 2) (r : ℝ) : Prop where
  positive : 0 < r
  off : ∀ k, radius (x k - c) ≠ r

theorem Avoids.gap (h : Avoids x c r) :
    ∃ w, 0 < w ∧ w < r ∧ ∀ k, w < |radius (x k - c) - r| := by
  have he : ∀ᶠ w : ℝ in 𝓝[>] 0, w < r ∧ ∀ k, w < |radius (x k - c) - r| :=
    eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds h.positive).and
      (eventually_all.mpr fun k => eventually_lt_nhds
        (abs_pos.mpr (sub_ne_zero.mpr (h.off k)))))
  obtain ⟨w, hw, h₀⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨w, h₀, hw.1, hw.2⟩

theorem word_continuousOn (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hx : Function.Injective x) (hw : ∀ k, w < |radius (x k - c) - r|)
    (a : Label) (l : Fin n → Label) :
    ContinuousOn (fun p => G (n + 1) (Fin.cons a l) (Fin.cons p x)) (shellSet c r w) := by
  have hc : Continuous fun p : Point 2 => (Fin.cons p x : Config 2 (n + 1)) :=
    continuous_id.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_const
  refine (hg _ _).continuousOn.comp hc.continuousOn fun p hp => ?_
  refine Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => ?_, hx⟩
  have h : |radius (p - c) - r| ≤ w := hp
  rw [← hk] at h
  exact (hw k).not_ge h

/-- Integrability holds for all labels. -/
theorem density_integrable (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hx : Function.Injective x) (h : Avoids x c r) (l : Fin n → Label) :
    IntegrableOn (density G l x c r) {q | radius q < r} := by
  obtain ⟨w, hw, hw', hd⟩ := h.gap
  exact (ball_flux hw hw' fun i => word_continuousOn hg hx hd (vector i) l).1

/-- The rotation of the enclosed spins equals the negative outward flux. -/
theorem magnetic_flux (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hr : RepresentsCurrent G L) (hw : UnitWard μ L)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hx : Function.Injective x) (ha : Avoids x c r) (l : Fin n → Fin 2) :
    ballFlux G (spin ∘ l) x c r =
      ∑ k, if radius (x k - c) < r then turn (l k) * K n (exchange k l) x else 0 := by
  obtain ⟨w, hw₀, hw₁, hd⟩ := ha.gap
  have hc (i : Fin 3) := word_continuousOn hg hx hd (vector i) (spin ∘ l)
  have hb := (ball_flux hw₀ hw₁ hc).2
  refine hb.trans ?_
  rw [shellFlux_eq hw₀ hw₁ hc, neg_neg]
  intro v hv hvw θ hθ
  have hv₁ := hvw.trans_lt hw₁
  let ξ : RealTest := (capAngle_compact hv.le ha.positive hθ c).toSchwartzMap
    (capAngle_smooth hθ.smooth c)
  have hξ : HasCompactSupport ⇑ξ := capAngle_compact hv.le ha.positive hθ c
  have hs (i : Fin 3) (p : Point 2) : slope ξ i p = capSlope θ i (p - c) :=
    slope_capAngle hθ.smooth c i p
  have hclear : Clear ξ x := by
    refine ⟨hx, fun i k hk => ?_⟩
    have hsub : tsupport (slope ξ i) ⊆ shellSet c r v := by
      refine closure_minimal (fun p hp => ?_) (shellSet_compact c r v).isClosed
      by_contra hn
      exact hp (cap_gradient hv.le hv₁ hθ i (not_le.mp hn))
    have h' : |radius (x k - c) - r| ≤ v := hsub hk
    exact (hvw.trans_lt (hd k)).not_ge h'
  have hm := gradient_eq_rotated h hr hw hg hξ hclear l
  have hi (i : Fin 3) : Integrable fun p => capSlope θ i (p - c) *
      G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (Fin.cons p x) := by
    have hcs := (Current.Insertion.capSlope_continuous (hθ.smooth.of_le (by simp)) i).comp
      (continuous_id.sub (continuous_const (y := c)))
    refine ((hcs.continuousOn.mul ((hc i).mono fun p hp => ?_)).integrableOn_compact
      (shellSet_compact c r v)).integrable_of_forall_notMem_eq_zero fun p hp => ?_
    · exact (show |radius (p - c) - r| ≤ v from hp).trans hvw
    · have h₀ := cap_gradient hv.le hv₁ hθ i (c := c) (not_le.mp hp)
      rw [slope_capAngle hθ.smooth] at h₀
      change capSlope θ i (p - c) * _ = 0
      rw [h₀, zero_mul]
  rw [integral_finsetSum _ fun i _ => hi i]
  have hl : (∑ i, ∫ p, capSlope θ i (p - c) *
      G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (Fin.cons p x)) = gradientFlow G ξ l x := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    rw [hs]
    rfl
  rw [hl, hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hvw.trans_lt (hd k)
  change _ * θ (radius (x k - c) ^ 2) = _
  have hn : 0 ≤ radius (x k - c) := Real.sqrt_nonneg _
  split_ifs with hin
  · rw [abs_of_neg (sub_neg.mpr hin)] at hk
    rw [hθ.inner _ (pow_le_pow_left₀ hn (by linarith) 2), mul_one]
  · have hge := not_lt.mp hin
    rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hk
    rw [hθ.outer _ (pow_le_pow_left₀ (by linarith [ha.positive]) (by linarith) 2), mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
