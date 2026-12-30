module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Velocity
public import UniqueCFT.Analysis.Rigidity.Ward.ChannelFlux

/-! The neutral flux of an insertion through a shell is a cocycle of the dilations when the
correlations of two and three labels satisfy the conformal Ward law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector Cutoff separation extend)
open UniqueCFT.Rigidity.Ward (Flux WardLaw Joint flow pairAt annulus projected extendSlots)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated neutral kernel Grid.point pairSite)

local instance jetComplete (N : ℕ) : CompleteSpace (Jet ℂ N) := FiniteDimensional.completeSpace ℝ (Jet ℂ N)

variable {a M} {q n : ℕ} {T e : ℝ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

theorem slotRows_congr (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (V : Spectrum s T)
    (x : Region q) {c c' : Fin q → Fin r → Jet ℂ n} (i : Fin q) (hc : ∀ l, l ≠ i → c l = c' l) :
    slotRows p w φ V e x c i = slotRows p w φ V e x c' i := by
  refine ContinuousLinearMap.ext fun g => ?_
  rw [slotRows_apply,slotRows_apply]
  exact sum_congr rfl fun k _ => congrArg (·*_) (prod_congr rfl fun l _ => by rw [hc l.1 l.2])

theorem more_joint (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (h : Available s)
    [Nontrivial (Fin q)] {y : UniqueCFT.Rigidity.Profile.Config (Option (Fin q))}
    (hy : y ∈ (separation (Option (Fin q))).region) : Joint (moreKernel a M p w φ q) y := by
  have : Nontrivial (Fin (q+1)) := (finSuccEquiv q).nontrivial
  refine ⟨more_slots a M p w φ y,fun c => ?_⟩
  have h₁ := relabel_region (finSuccEquiv q) hy
  rw [region_separated] at h₁
  have h₂ := (arc_joint a M p w φ h h₁).diff (c ∘ finSuccEquiv q)
  let F : UniqueCFT.Rigidity.Profile.Config (Option (Fin q)) × (Option (Fin q) → Fin r → Jet ℂ n) →L[ℝ]
      Region (q+1) × (Fin (q+1) → Fin r → Jet ℂ n) :=
    (ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj (finSuccEquiv q j.1,j.2)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (finSuccEquiv q i)).comp (ContinuousLinearMap.snd ℝ _ _))
  exact DifferentiableAt.comp (g := Function.uncurry (arcKernel a M p w φ (q+1))) (f := F) (y,c) h₂
    F.differentiableAt

/-- The critical channel scales under every dilation. -/
theorem critical_pairing (hu : Moves a M w ψ u) (h : Available s) (V₃ : Spectrum s 3)
    (hk : WardLaw (rate a M w (lower a M ψ)) (moreKernel a M p w (lower a M ψ) 2))
    {x y : Vector} (hx : x ≠ 0) (hy : y ≠ 0) (t : ℝ) (c c' : Fin r → Jet ℂ n) :
    Real.exp (9*t) • slotRows p w (lower a M ψ) V₃ 3 (pairAt (Real.exp t • x)) ![0,c'] 0
      (legMap p w u ψ V₃ (Real.exp t • y) c) =
        slotRows p w (lower a M ψ) V₃ 3 (pairAt x) ![0,flow (rate a M w (lower a M ψ)) t c'] 0
          (legMap p w u ψ V₃ y (flow (rate a M w (lower a M ψ)) t c)) := by
  let D := rate a M w (lower a M ψ)
  have hx' := smul_ne_zero (Real.exp_pos t).ne' hx
  have hy' := smul_ne_zero (Real.exp_pos t).ne' hy
  obtain ⟨T₁,h₁⟩ := triple_expansion p w ψ u h (Real.exp t • x) hx' c c'
  obtain ⟨T₂,h₂⟩ := triple_expansion p w ψ u h x hx (flow D t c) (flow D t c')
  obtain ⟨V⟩ := h.2 (max 3 (max T₁ T₂)) (le_max_left _ _)
  have hT : (3:ℝ) ≤ max 3 (max T₁ T₂) := le_max_left _ _
  have ha := h₁ _ ((le_max_left _ _).trans (le_max_right _ _)) V
  have hb := h₂ _ ((le_max_right _ _).trans (le_max_right _ _)) V
  let C := levelChannels p hu h V
  have hkey := C.extract hy' hy (UniqueCFT.Rigidity.Ward.Expands.smul
    (L := fun i => levelRead p w ψ V ![c,c'] 0 i (pairAt (Real.exp t • x))) ha (Real.exp (9*t))) hb (by
      have ht : Tendsto (fun N : ℕ => C.r^N • y) atTop (𝓝 0) := by
        simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one C.ratio.1.le C.ratio.2).smul_const y
      filter_upwards [ht.eventually (eventually_ne_nhds hx.symm)] with N hN
      rw [smul_comm (C.r^N) (Real.exp t)]
      exact UniqueCFT.Rigidity.Ward.triple_dilation hk (fun _ hs => more_joint p _ h hs)
        (velocity_rate hu) hx (smul_ne_zero (pow_ne_zero _ C.ratio.1.ne') hy) hN c c' t)
  have hsep (x : Vector) (hx : x ≠ 0) : pairAt x ∈ separated (1+1) := pair_region hx
  have hleg (y : Vector) (c : Fin r → Jet ℂ n) : legMap p w u ψ V₃ y c = levelRow p w ψ u V₃ 3 y c := by
    funext j
    change ∑ i, legJet p w ψ u V₃ j (neutral p w i) y*c i = ∑ i, c i*_
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hfree (x : Vector) (c c' c₁ : Fin r → Jet ℂ n) :
      slotRows p w (lower a M ψ) V₃ 3 (pairAt x) ![c₁,c'] 0 =
        slotRows p w (lower a M ψ) V₃ 3 (pairAt x) ![0,c'] 0 :=
    slotRows_congr p (lower a M ψ) V₃ (pairAt x) 0 fun l hl => by
      fin_cases l
      · exact (hl rfl).elim
      · rfl
  have hcrit (x y : Vector) (hx : x ≠ 0) (hy : y ≠ 0) (c c' : Fin r → Jet ℂ n) :
      levelRead p w ψ V ![c,c'] 0 (three v _) (pairAt x) (levelTable p w ψ u V 3 y) =
        slotRows p w (lower a M ψ) V₃ 3 (pairAt x) ![0,c'] 0 (legMap p w u ψ V₃ y c) := by
    rw [hleg,← hfree x c c' c]
    exact (critical_change (q := 1) h V₃ V hT (hsep x hx) ![c,c'] 0 hy c).symm
  rw [← hcrit _ _ hx' hy' c c',← hcrit _ _ hx hy]
  exact hkey

theorem pair_injective {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (h : Available s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) {c c' : Fin r → Jet ℂ n}
    (hc : ∀ y, arcKernel a M p w φ 2 (pairAt (Grid.point (width m) 0 Pair.axisSite)) ![c,y] =
      arcKernel a M p w φ 2 (pairAt (Grid.point (width m) 0 Pair.axisSite)) ![c',y]) : c = c' := by
  let A := Pair.arcTable p a M w φ Pair.axisSite
  have hA : IsUnit A.det := by
    have h₀ := Pair.arc_table_origin p a M w φ (Plane.Vertex.joint v.system hν hS hf hQ)
    have h₃ := RingHom.map_det (Jet.constant ℂ n).toRingHom A
    have h₄ : (Jet.constant ℂ n).toRingHom.mapMatrix A = 1 := h₀
    rw [h₄,Matrix.det_one] at h₃
    exact Jet.isUnit_iff.mpr (by
      change Jet.constant ℂ n A.det ≠ 0
      rw [show Jet.constant ℂ n A.det = 1 from h₃]
      exact one_ne_zero)
  have hK (x y : Fin r → Jet ℂ n) : arcKernel a M p w φ 2
      (pairAt (Grid.point (width m) 0 Pair.axisSite)) ![x,y] = ∑ j, y j*(A.transpose.mulVec x) j := by
    have h₅ : arcKernel a M p w φ (1+1) (pairAt (Grid.point (width m) 0 Pair.axisSite)) (Fin.cons x ![y]) =
        _ := arc_cons p w φ x ![y] _
    refine Eq.trans ?_ (h₅.trans ?_)
    · rfl
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r)) _ _ fun k => ?_
    change _ = y (k 0)*∑ i, A i (k 0)*x i
    rw [mul_sum,Fin.prod_univ_one]
    refine sum_congr rfl fun i _ => ?_
    have h₆ : (Fin.cons (neutral p w i) fun i : Fin 1 => neutral p w (k i) : Fin 2 → Label s) =
        Smooth.block p w i (k 0) := by
      funext l
      fin_cases l <;> rfl
    rw [h₆,← point_pair,Smooth.kernel_gram a M h p w i (k 0) Pair.axis_ne]
    change y (k 0)*x i*A i (k 0) = _
    ring
  have h₇ : A.transpose.mulVec c = A.transpose.mulVec c' := by
    funext j
    have h₈ := hc (Pi.single j 1)
    simp only [hK,Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at h₈
    exact h₈
  have hT : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have h₉ := congrArg (A.transpose⁻¹.mulVec) h₇
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hT,Matrix.one_mulVec,
    Matrix.one_mulVec] at h₉

/-- The generator of the neutral flux. -/
def fluxRate (p : Projection z) (w : Letter.Period.Neutral s)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n) (V : Spectrum s 3)
    (h : Available s) (χ : Vector → ℝ) : (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n) :=
  ∫ x, fderiv ℝ χ x (-x) • projected (neutralPart p w ψ V h) (legMap p w u ψ V) x

theorem leg_flux (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Round v χ) {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ) (V : Spectrum s 3)
    (hk₂ : WardLaw (rate a M w (lower a M ψ)) (arcKernel a M p w (lower a M ψ) 2))
    (hk₃ : WardLaw (rate a M w (lower a M ψ)) (moreKernel a M p w (lower a M ψ) 2)) :
    Flux (rate a M w (lower a M ψ)) (legFlux p w u ψ V h χ) (fluxRate p w ψ u V h χ) := by
  have hg := legMap_continuous p w u ψ V h
  have hx : Grid.point (width m) 0 Pair.axisSite ≠ 0 := by
    intro h₀
    have h₁ := congrFun h₀ 0
    simp only [Grid.point,Pair.axisSite,Pi.single_eq_same,Int.cast_one,pow_zero,div_one,Pi.zero_apply,
      one_ne_zero] at h₁
  refine UniqueCFT.Rigidity.Ward.annulus_flux hχ
    (UniqueCFT.Rigidity.Ward.projected_continuous _ hg)
      (UniqueCFT.Rigidity.Ward.shell_identity (I := neutralRows p w ψ V)
        (H := fun x c' => slotRows p w (lower a M ψ) V 3 (pairAt x) ![0,c'] 0) hχ hg hk₂
          (fun y hy => arc_joint a M p w (lower a M ψ) h (region_separated (q := 2) ▸ hy)) hx
            (fun c c' hc => pair_injective p hν hS hf hQ h (lower a M ψ) hc) (fun x hx c c' => ?_)
              (fun c t => leg_neutral V hu h hν hS hf hQ hχ hs hγ c t)
                fun y hy t c c' => critical_pairing p hu h V hk₃ hx hy t c c')
  have h₁ := slotRows_neutral (q := 1) p w (lower a M ψ) h V le_rfl (pair_region hx) ![0,c'] 0 c
  refine Eq.trans h₁ (congrArg (arcKernel a M p w (lower a M ψ) 2 (pairAt x)) ?_)
  funext l
  fin_cases l <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
