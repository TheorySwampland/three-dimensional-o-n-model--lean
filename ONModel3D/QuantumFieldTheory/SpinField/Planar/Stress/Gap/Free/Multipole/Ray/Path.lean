module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Limit

/-! # Limits of complete charge trajectories -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray

open Filter Tier Grading
open scoped ContDiff InnerProductSpace Topology Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : E →ₗᵢ[ℝ] H} {X : Module.End ℝ E}

def trajectories (R : Action E) (ι : E →ₗᵢ[ℝ] H) : Submodule ℝ (ℝ → E) where
  carrier := {u | ∀ X, Word R X → Arrives ι (fun r => X (u r))}
  zero_mem' := fun _ _ => ⟨0,by simp⟩
  add_mem' := by
    intro u v hu hv X hx
    obtain ⟨a,ha⟩ := hu X hx
    obtain ⟨b,hb⟩ := hv X hx
    exact ⟨a+b,by simp only [Pi.add_apply,map_add]; exact ha.add hb⟩
  smul_mem' := by
    intro c u hu X hx
    obtain ⟨a,ha⟩ := hu X hx
    exact ⟨c • a,by simp only [Pi.smul_apply,map_smul]; exact ha.const_smul _⟩

abbrev Path (R : Action E) (ι : E →ₗᵢ[ℝ] H) := ↥(trajectories R ι)

def applyWord (hx : Word R X) : Module.End ℝ (Path R ι) where
  toFun u := ⟨fun r => X (u.val r),fun _ hY => u.property _ (hY.mul hx)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => X.map_add _ _)
  map_smul' c _ := Subtype.ext (funext fun _ => X.map_smul c _)

theorem applyWord_eq (hx : Word R X) (u : Path R ι) (r : ℝ) :
    (applyWord hx u).val r = X (u.val r) := rfl

def endpoint (u : Path R ι) : H := (u.property 1 .one).choose

theorem converges (u : Path R ι) :
    Tendsto (fun r => ι (u.val r)) (𝓝[>] 0) (𝓝 (endpoint u)) :=
  (u.property 1 .one).choose_spec

def finish (R : Action E) (ι : E →ₗᵢ[ℝ] H) : Path R ι →ₗ[ℝ] H where
  toFun := endpoint
  map_add' u v := by
    apply tendsto_nhds_unique (converges (u+v))
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    exact (converges u).add (converges v)
  map_smul' c u := by
    apply tendsto_nhds_unique (converges (c • u))
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul]
    exact (converges u).const_smul c

abbrev Limit (R : Action E) (ι : E →ₗᵢ[ℝ] H) := ↥(LinearMap.range (finish R ι))

def last (R : Action E) (ι : E →ₗᵢ[ℝ] H) : Path R ι →ₗ[ℝ] Limit R ι :=
  (finish R ι).rangeRestrict

theorem tendsto_last (u : Path R ι) :
    Tendsto (fun r => ι (u.val r)) (𝓝[>] 0) (𝓝 (last R ι u).val) := converges u

theorem tendsto_pair (u v : Path R ι) :
    Tendsto (fun r => ⟪u.val r,v.val r⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪last R ι u,last R ι v⟫_ℝ) := by
  simpa only [LinearIsometry.inner_map_map] using! (tendsto_last u).inner (𝕜 := ℝ) (tendsto_last v)

theorem adjoint_last (hr : R.Law) (hb : R.Radial (Jet.pairing E)) (hx : Word R X) :
    ∃ Y, ∃ hy : Word R Y, ∀ u v : Path R ι,
      ⟪last R ι (applyWord hx u),last R ι v⟫_ℝ =
        ⟪last R ι u,last R ι (applyWord hy v)⟫_ℝ := by
  obtain ⟨Y,hy,h⟩ := hx.adjoint hr hb
  refine ⟨Y,hy,fun u v => tendsto_nhds_unique (tendsto_pair (applyWord hx u) v) ?_⟩
  exact (tendsto_pair u (applyWord hy v)).congr (fun _ => (h _ _).symm)

def pick (R : Action E) (ι : E →ₗᵢ[ℝ] H) : Limit R ι →ₗ[ℝ] Path R ι :=
  ((finish R ι).rangeRestrict.exists_rightInverse_of_surjective
    (finish R ι).range_rangeRestrict).choose

theorem last_pick (x : Limit R ι) : last R ι (pick R ι x) = x :=
  DFunLike.congr_fun ((finish R ι).rangeRestrict.exists_rightInverse_of_surjective
    (finish R ι).range_rangeRestrict).choose_spec x

theorem represent (x : Limit R ι) : ∃ u, last R ι u = x := ⟨_,last_pick x⟩

def induced (ι : E →ₗᵢ[ℝ] H) (hx : Word R X) : Module.End ℝ (Limit R ι) :=
  (last R ι).comp ((applyWord hx).comp (pick R ι))

theorem induced_last (hr : R.Law) (hb : R.Radial (Jet.pairing E))
    (hx : Word R X) (u : Path R ι) :
    induced ι hx (last R ι u) = last R ι (applyWord hx u) := by
  obtain ⟨Y,hy,h⟩ := adjoint_last (ι := ι) hr hb hx
  apply ext_inner_right ℝ
  intro y
  obtain ⟨v,rfl⟩ := represent y
  change ⟪last R ι (applyWord hx (pick R ι (last R ι u))),_⟫_ℝ = _
  rw [h,h,last_pick]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray
end
